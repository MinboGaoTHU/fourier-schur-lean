import Reference.MatrixMultiplication.TreeBound
import Reference.CircuitPrimitives.WidthSubset
import Reference.Workspace.PrintMass
import Reference.MatrixMultiplication.Supplied
import Reference.Uniformity.PositiveOracleStable
import Reference.MatrixMultiplication.Tables
import Reference.MatrixMultiplication.Bill
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Encodings.RectCreateRoute
import Reference.Workspace.Rate
import Reference.Interactions.LedgerChosen
import Reference.CircuitAssembly.GroverBundle
import Reference.Workspace.Step

-- Exterior Flow Orbit Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The nonrecursive charge on one tensor subroutine and the sum of
the lengths of its Fourier children. No asymptotic identities are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open RecursionNode (segment_cover segment_fit segmentList residueCost invoice invoice_four
  invoice_flat tensorCalls)
open QueryPhysical (squares)
open Recursion (radius weight radius_full)
variable {b k a G : ℕ} {p u r : ℝ}

theorem body_bound (hb : 1 ≤ b) (hg : 1 ≤ G) (ha : (a:ℝ) ≤ b*G) (hu : 0 < u)
    (hstep : u+loss k ≤ r) :
    residueCost u (size k b) a ≤
      (a:ℝ)^2 * ((b:ℝ)^r * ((2*(G:ℝ)^2+1)*(G:ℝ)^⌈u⌉₊)) := by sorry

theorem child_factor (hb : 1 ≤ b) (hp : 0 ≤ p) (hstep : (1-loss k/2)*p ≤ r)
    (ha : a ≤ size k b) :
    weight p a a ≤ (a:ℝ)*((b:ℝ)^r * (2:ℝ)^⌈p/2⌉₊) := by sorry

theorem linear_sum (S : List ℕ) (f : ℕ → ℝ) (z : ℝ)
    (h : ∀ i ∈ S, f i ≤ (i:ℝ)*z) :
    (S.map f).sum ≤ (S.sum:ℝ)*z := by sorry

theorem quadratic_sum (S : List ℕ) (f : ℕ → ℝ) (z : ℝ)
    (h : ∀ i ∈ S, f i ≤ (i:ℝ)^2*z) :
    (S.map f).sum ≤ (squares S:ℝ)*z := by sorry

def childRate (p : ℝ) (E i j : ℕ) := weight p i j * (E:ℝ)

theorem child_bound (hb : 1 ≤ b) (hp : 0 ≤ p) (hstep : (1-loss k/2)*p ≤ r)
    (E a : ℕ) :
    invoice (childRate p E) (tensorCalls (size k b) a) ≤
      (a:ℝ)^2 * ((b:ℝ)^r * (4*(2:ℝ)^⌈p/2⌉₊ * E)) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Main Space Print Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relate the concrete, offset-annotated scan to the tree budget. The
three-entry Fourier blocks retain all multiplicities through reversals. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open RecursionNodePrint (Mark usable)
open RowEncoding.Driver (stream stream_fast readMark root_read)
open RecursionNode (Site program fourierChildren requestList capacities)
open EffectiveLibraryBits TMList A2TM

theorem refs_append (l r : List Entry) : refs (l++r) = refs l ++ refs r := by sorry

theorem refs_turn (l : List Entry) : refs (turn l) = (refs l).reverse := by sorry

theorem refs_insert (p : ℕ) (b : Bool) (l : List Entry) :
    refs (insert p b l) = if b then (refs l).reverse else refs l := by sorry

def flatten (l : List Located) := l.flatMap (fun i => insert i.1 false i.2.vals)

theorem fold_refs (l : List Marker) (r : Result) :
    refs (flatten (l.foldl move r).2.vals) =
      refs (flatten r.2.vals) ++ l.flatMap (fun x => refs x.2.2.vals) := by sorry

theorem refs_placed (l : List Marker) : refs (placed l) = l.flatMap (fun x => refs x.2.2.vals) := by sorry

abbrev Guide := ℕ → ℕ → ℕ → ℕ → Mark → Marker

def recipe (g : Guide) (L m w a : ℕ) :=
  turn (placed ((stream L m w).map (g L m w a)))

def Simple (g : Guide) := ∀ {α : Type} [Data α] {L m w a : α → ℕ} {q : α → Mark},
  Small L → Small m → Small w → Small a → Fast q →
  Fast (fun i => g (L i) (m i) (w i) (a i) (q i))

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem local_recipe {g : Guide} (h : Simple g) : Local (recipe g) := by sorry

def encode (k : ℕ × ℕ × ℕ) := Nat.pair k.1 (Nat.pair k.2.1 k.2.2)
def decode (n : ℕ) := (n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2)
theorem decode_encode (k : ℕ × ℕ × ℕ) : decode (encode k) = k := by sorry

def namesAt (L m w a : ℕ) (q : Site) :=
  (q.requests L m).map (fun k => encode (k.1,min w k.1,a+7))

def tickets (L m w a : ℕ) : RowEncoding.Ports := fun q =>
  let n := namesAt L m w a q
  match q with
  | .perm _ _ true => (n.reverse,[])
  | _ => (n,[])

theorem labels (L m w a : ℕ) (q : Site) :
    RowEncoding.traffic (tickets L m w a) q = namesAt L m w a q := by sorry

def Indexed (g : Guide) : Prop := ∀ {L m w : ℕ}, usable L m w → ∀ a : ℕ,
  ∀ z ∈ stream L m w, ((refs (g L m w a z).2.2.vals).map encode).Perm
    (readMark (tickets L m w a) z)

theorem flat_perm {α β : Type} (f g : α → List β) {l : List α}
    (h : ∀ z ∈ l, (f z).Perm (g z)) :
    (l.flatMap f).Perm (l.flatMap g) := by sorry

theorem proper_recipe {g : Guide} (h : Indexed g) : Proper (recipe g) := by sorry

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Horner Finite Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both concrete programs implement their permutations on arbitrary
arrays with identical clean workspace. The estimate below also holds
for unnormalized cell averages and for any finite reference. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6150
noncomputable section
namespace FourierSchur.MainHorner.FiniteGrid

open Model NandCompiler SmallUniform
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat decode)
open ShearGatesReference (Levels)
open ShearGatesCost (Reg)
open ShearGatesPhysical (relative)
open ShearGatesHorner (control)
open ShearGatesBudget (work)
open MainShearEnd (regs regs_apply regSize bitPerm bitPerm_code prepared transformed reference)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {n p κ N : ℕ}
variable {C : Circuit N} {F : Block n p → Mat n}
variable {valid : Block n p → Mat n → Prop}

def Exact (κ : ℕ) (F : Block n p → Mat n) (C : Circuit N) : Prop :=
  ∃ h : regSize n p (2*κ) ≤ N, ∀ v : Space (regSize n p (2*κ)),
    run C (ReachPad h v) = ReachPad h (quantum (bitPerm F (2*κ)) v) ∧
    run (dagger C) (ReachPad h (quantum (bitPerm F (2*κ)) v)) = ReachPad h v

theorem exact_on_all (h : regSize n p (2*κ) ≤ N)
    (hv : ∀ x : Reg n p (2*κ), run C (basisPad N (reg x)) =
      basisPad N (reg (relative F (2*κ) x))) :
    Exact κ F C := by sorry

def Estimate (κ : ℕ) (valid : Block n p → Mat n → Prop) (C : Circuit N) : Prop :=
  ∃ h : regSize n p (2*κ) ≤ N,
    ∀ (R : Type) [Fintype R] (U : Block n p → Mat n) (s : Finset (Levels n))
      (l : ℕ), (∀ u ∈ s, ∑ i, u i ≤ l) →
    ∀ (α : R → Block n p → ℂ), (∑ r, ∑ j, ‖α r j‖^2 = 1) →
    ∀ (x : R → Block n p → Levels n → ℂ),
      (∀ r j, α r j ≠ 0 → ∑ u ∈ s, ‖x r j u‖^2 = 1) →
      (∀ r j, α r j ≠ 0 → valid j (U j)) →
      let src := fun r => ReachPad h (prepared (2*κ) s α x r)
      let dst := fun r => ReachPad h (transformed (2*κ) s α x U r)
      let B := FiniteShears.squaredBound n l (Grid.spacing (2^(2*κ)))
      (∑ r, ‖run C (src r) - dst r‖^2) ≤ B ∧
      (∑ r, ‖run (dagger C) (dst r) - src r‖^2) ≤ B

theorem estimate (hk : 2 ≤ κ) (hc : Exact κ F C)
    (ha : ∀ j V, valid j V → V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      ‖F j - V‖ ≤ Grid.spacing (2^(2*κ))^2) :
    Estimate κ valid C := by sorry

end FourierSchur.MainHorner.FiniteGrid

end
end

-- Main Horner Search
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The selected integer identity supplies all three coefficient tables and
the exact odd division used in the recursive binary multiplier. Its fixed
rank gap bounds all matrix sizes, including padding to a radix power. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 5700
namespace FourierSchur.MainHorner.Tables
open MainShear (Divisor Scheme Family clock)
variable {d p q n w : ℕ} {τ : ℝ}

def divisor (hd : 0 < d) : Divisor d :=
  ⟨shift hd,d / 2^(shift hd),(shift_spec hd).1,(shift_spec hd).2.1,(shift_spec hd).2.2⟩

def compile (x : Candidate) (h : Valid p q x) : Scheme where
  v := x.1
  R := x.2.1
  d := x.2.2.1
  rad := h.1
  capacity := h.2.1
  D := divisor h.2.2.1
  a := table x.2.2.2.1
  b := table x.2.2.2.2.1
  c := table x.2.2.2.2.2
  exact_mul := (certified_iff _ _ _ _).mp h.2.2.2.2

def select (p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Scheme :=
  compile (search p q hq hp) (search_spec hq hp)

theorem select_rate (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) :
    ((select p q hq hp).R:ℝ) < ((select p q hq hp).v:ℝ)^τ := by sorry

noncomputable section

theorem volume_bound (S : Scheme) (hτ : 0 ≤ τ) (hr : (S.R:ℝ) < (S.v:ℝ)^τ)
    (hn : 0 < n) : (S.volume n:ℝ) ≤ (S.v:ℝ)^τ * (n:ℝ)^τ := by sorry

def fee (S : Scheme) := 1000*(S.R+1)*(S.d+1)^2

theorem fee_pos (S : Scheme) : 0 < fee S := by sorry

theorem low_bound (S : Scheme) (hτ : 0 ≤ τ) (hr : (S.R:ℝ) < (S.v:ℝ)^τ)
    (hn : 0 < n) (hw : 0 < w) :
    ((S.low hn hw).count:ℝ) ≤ ((S.v:ℝ)^τ * (fee S:ℝ)) * (n:ℝ)^τ *
      ((w:ℝ) + ↑(Nat.clog 2 n) + 1)^6 := by sorry

def family (S : Scheme) (hτ : 0 ≤ τ) (hr : (S.R:ℝ) < (S.v:ℝ)^τ) : Family τ where
  low := S.low
  run := S.run
  print := S.print
  K := (S.v:ℝ)^τ * (fee S:ℝ)
  pos := by
    have hv := S.hv
    have hf := fee_pos S
    positivity
  bound := low_bound S hτ hr

def rational (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) : Family τ :=
  family (select p q hq hp) (by linarith [Rank.two_le_omega]) (select_rate hq hp ht)

theorem product_exists (hτ : Rank.omega < τ) :
    ∃ F : Family τ, ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q),
      (p:ℝ)/q < τ ∧ ∀ n w (hn : 0 < n) (hw : 0 < w),
        F.low hn hw = (select p q hq hp).low hn hw := by sorry

end
end FourierSchur.MainHorner.Tables

end

-- Main Horner Blocked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The enlarged rank budget is paid for by the same selected tables at
every recursive call and every word length. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace FourierSchur.MainHorner.Tables
open MainShear (Scheme)
variable {p q n : ℕ} {τ : ℝ}

def blocked (m p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Scheme :=
  compile (forPasses m p q hq hp) (passes_spec m hq hp).1

theorem blocked_rate (m : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q)
    (ht : (p:ℝ)/q ≤ τ) :
    let S := blocked m p q hq hp
    ((m*S.R:ℕ):ℝ) < (S.v:ℝ)^τ := by sorry

theorem blocked_volume (m : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q)
    (ht : (p:ℝ)/q ≤ τ) (hn : 0 < n) :
    let S := blocked m p q hq hp
    (((m*S.R)^S.depth n:ℕ):ℝ) ≤ (S.v:ℝ)^τ * (n:ℝ)^τ := by sorry

theorem with_passes (hτ : Rank.omega < τ) (m : ℕ) :
    ∃ S : Scheme, ((m*S.R:ℕ):ℝ) < (S.v:ℝ)^τ := by sorry

theorem effective_with_passes (m k : ℕ) (hk : 0 < k) :
    let S := blocked m (9*k+1) (4*k) (by positivity) (exponent_gt hk)
    ((m*S.R:ℕ):ℝ) < (S.v:ℝ)^exponent k ∧
      ∀ n : ℕ, 0 < n → (((m*S.R)^S.depth n:ℕ):ℝ) ≤
        (S.v:ℝ)^exponent k * (n:ℝ)^exponent k := by sorry

end FourierSchur.MainHorner.Tables

end

-- Main Horner Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary input to the two versions of the finite-grid circuit in E.3.
The word width, matrix order, grid level and binary point are independent.
In each case a single program works for every reference and every degree. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.FiniteGrid

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat decode)
open ShearGatesHorner (control precision)
open ShearGatesBudget (work parameter)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
variable {n p κ d N : ℕ} {τ : ℝ}

def key (n p κ d : ℕ) := Nat.pair n (Nat.pair p (Nat.pair κ d))
def order (i : ℕ) := max 1 i.unpair.1
def word (i : ℕ) := max 1 i.unpair.2.unpair.1
def level (i : ℕ) := max 2 i.unpair.2.unpair.2.unpair.1
def point (i : ℕ) := min i.unpair.2.unpair.2.unpair.2 (word i)

theorem order_pos (i : ℕ) : 0 < order i := by sorry

theorem word_pos (i : ℕ) : 0 < word i := by sorry

theorem level_two (i : ℕ) : 2 ≤ level i := by sorry

theorem point_le (i : ℕ) : point i ≤ word i := by sorry

theorem binary : Fast order ∧ Fast word ∧ Fast level ∧ Fast point := by sorry

theorem unpack (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (hd : d ≤ p) :
    let i := key n p κ d
    order i = n ∧ word i = p ∧ level i = κ ∧ point i = d := by sorry

def Outcome (n p κ d : ℕ) (C D : Σ N, Circuit N) (K J τ : ℝ) : Prop :=
    let B := ShearEndBudget.bound K τ n p κ
    let G := J * (n:ℝ)^τ * (parameter n p κ:ℝ)^6
    ((C.1 + C.2.length:ℕ):ℝ) ≤ B ∧ ((C.1 + (dagger C.2).length:ℕ):ℝ) ≤ B ∧
    ((D.1 + D.2.length:ℕ):ℝ) ≤ G ∧ ((D.1 + (dagger D.2).length:ℕ):ℝ) ≤ G ∧
    Exact (n:=n) (p:=p) κ (control κ d (work p κ d)) C.2 ∧
    Estimate (n:=n) (p:=p) κ (ShearGates.Hamiltonian d) C.2 ∧
    Exact (n:=n) (p:=p) κ (decode d) D.2 ∧
    Estimate (n:=n) (p:=p) κ (ShearGates.Supplied κ d) D.2

def Physical (τ : ℝ) (C D : ℕ → Σ N, Circuit N) : Prop :=
    Uniform parameters (fun i => (C i).1) (fun i => (C i).2) ∧
    Uniform parameters (fun i => (C i).1) (fun i => dagger (C i).2) ∧
    Uniform parameters (fun i => (D i).1) (fun i => (D i).2) ∧
    Uniform parameters (fun i => (D i).1) (fun i => dagger (D i).2) ∧
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ n p κ d : ℕ, 0 < n → 0 < p → 2 ≤ κ → d ≤ p →
      Outcome n p κ d (C (key n p κ d)) (D (key n p κ d)) K J τ

variable (F : Family τ)

def exponential (i : ℕ) : Σ N, Circuit N :=
  ⟨_,program F (order_pos i) (word_pos i) (level_two i) (point i)⟩

def supplied (i : ℕ) : Σ N, Circuit N :=
  ⟨_,Supplied.gates F (order_pos i) (word_pos i) (level_two i) (point i)⟩

theorem outcome (hτ : Rank.omega < τ) (i : ℕ) :
    Outcome (order i) (word i) (level i) (point i) (exponential F i) (supplied F i)
      (programFee F) (Supplied.fee F) τ := by sorry

theorem physical (hτ : Rank.omega < τ) : Physical τ (exponential F) (supplied F) := by sorry

theorem uniform_E_3 (hτ : Rank.omega < τ) :
    ∃ C D : ℕ → Σ N, Circuit N, Physical τ C D := by sorry

theorem numerical_E_3 (k : ℕ) (hk : 0 < k) :
    let F := Tables.rational (p:=9*k+1) (q:=4*k) (by positivity) (Tables.exponent_gt hk) le_rfl
    Physical (Tables.exponent k) (exponential F) (supplied F) := by sorry

end FourierSchur.MainHorner.FiniteGrid

end
end

-- Main Horner Compact Tables
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A finite search with one spare pass pays for all internal additions
as well as the two recursive traversals. Both multiplier constants are
integer functions of the enumerated table and the rational exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6050
namespace FourierSchur.MainHorner.Device.Compact

open MainShear (Scheme)
open MainSpace (Family)
open Tables (blocked blocked_rate treeFactor tree_bound)
variable {τ : ℝ} {p q n w : ℕ}

def bank (S : Scheme) := 65536*(S.R+1)^2*(S.d+1)^2
def timeFactor (S : Scheme) (p : ℕ) := bank S * treeFactor S.v p (S.v^2+2)
def spaceFactor (S : Scheme) := bank S * S.v^2

theorem timeFactor_pos (S : Scheme) (p : ℕ) : 0 < timeFactor S p := by sorry

theorem total_rate (S : Scheme) (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ)
    (hr : ((3*S.R:ℕ):ℝ) < (S.v:ℝ)^((p:ℝ)/q)) (hn : 0 < n) (hw : 0 < w) :
    (MainSpace.total S hn hw:ℝ) ≤
      (timeFactor S p:ℝ)*(n:ℝ)^τ*((w:ℝ)+↑(Nat.clog 2 n)+1)^6 := by sorry

noncomputable def fromTables (S : Scheme) (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ)
    (hr : ((3*S.R:ℕ):ℝ) < (S.v:ℝ)^((p:ℝ)/q)) : Family τ where
  low := MainSpace.low S
  run := MainSpace.low_run S
  print := MainSpace.low_print S
  K := (timeFactor S p:ℝ)
  pos := by exact_mod_cast timeFactor_pos S p
  bound hn hw := ⟨_,MainSpace.low_bound S hn hw,total_rate S hq ht hr hn hw⟩
  W := spaceFactor S
  room := MainSpace.low_room S

noncomputable def machine (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) :
    Family τ :=
  fromTables (blocked 3 p q hq hp) hq ht (blocked_rate 3 hq hp le_rfl)

theorem selected (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ)
    (hn : 0 < n) (hw : 0 < w) :
    (machine hq hp ht).low hn hw = MainSpace.low (blocked 3 p q hq hp) hn hw := by sorry

theorem constants (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) :
    let S := blocked 3 p q hq hp
    (machine hq hp ht).K = (timeFactor S p:ℝ) ∧ (machine hq hp ht).W = spaceFactor S := by sorry

end FourierSchur.MainHorner.Device.Compact

end

-- Main Bundle Count Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A binary request for coherent occupation conversion, with no external driver

The low component of the input specifies the number of planes, offset by two.
The high component specifies the reciprocal accuracy, offset by one. Both
directions use the registers and gates of the same generated circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place)
open ShearCells (Code boxC)
open BitCircuit (code)
open SmallEraseTM SmallUniform
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels valid)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open ElementarySize (IsPolynomial)
open scoped Classical LinearOccupationSort

theorem clock_small : Small clock := by sorry

theorem precision_small : Small precision := by sorry

abbrev scratch (z : ℕ) := mdDriver.scratch (modes z) (precision z)
abbrev total (z : ℕ) :=
  modes z * planeWidth (precision z) + scratch z + modes z * bits (modes z)

def circuit (z : ℕ) : Circuit (total z) :=
  mdDriver.encode (two_modes z) (two_precision z)

theorem width_fast : Fast total := by sorry

theorem generated :
    Uniform parameters total circuit ∧ Uniform parameters total (fun z => dagger (circuit z)) := by sorry

def input (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) : Space (total z) :=
  ∑ x ∈ S, α x • branch (MainCount.label x)
    (ket (zeroBits (modes z * planeWidth (precision z) + scratch z)))

theorem input_norm (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) :
    ‖input z S α‖ = Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

def sampled {m : ℕ} (κ : ℕ) (S : Finset (Labels m)) (α : Labels m → ℂ) :
    Space (m * planeWidth κ) := ∑ x ∈ S, α x • MainCount.output κ x

def address (m κ : ℕ) : Code (2^(2*κ)) (Fin m) ≃ Bits (m * planeWidth κ) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) (CountEncoding.cellWord (2*κ))).trans
    (Route.payload m (planeWidth κ))

theorem image_at {m κ : ℕ} (S : Finset (Labels m)) (α : Labels m → ℂ)
    (k : Code (2^(2*κ)) (Fin m)) :
    sampled κ S α (address m κ k) =
      CellPermutation.sample (Grid.spacing (2^(2*κ)) ^ m) (boxC k) (Packed.wave S α) := by sorry

def image (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) : Space (total z) :=
  branch (zeroBits (modes z * bits (modes z)))
    (clean (modes z * planeWidth (precision z)) (scratch z) (sampled (precision z) S α))

def tolerance (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) :=
  (denominator z:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2)

attribute [local irreducible] modes precision mdDriver denominator
theorem coherent (z : ℕ) (S : Finset (Labels (modes z))) (hv : ∀ x ∈ S, valid x)
    (α : Labels (modes z) → ℂ) :
    ‖run (circuit z) (input z S α) - image z S α‖ ≤ tolerance z S α ∧
    ‖run (dagger (circuit z)) (image z S α) - input z S α‖ ≤ tolerance z S α := by sorry

theorem normalized (z : ℕ) (S : Finset (Labels (modes z))) (hv : ∀ x ∈ S, valid x)
    (α : Labels (modes z) → ℂ) (hα : ‖input z S α‖ = 1) :
    ‖run (circuit z) (input z S α) - image z S α‖ ≤ (denominator z:ℝ)⁻¹ ∧
    ‖run (dagger (circuit z)) (image z S α) - input z S α‖ ≤ (denominator z:ℝ)⁻¹ := by sorry

theorem reference (z : ℕ) (S : Finset (Labels (modes z))) (hv : ∀ x ∈ S, valid x)
    {n r : ℕ} (e : Model.Layout n (total z) r) (v : Bits r → Labels (modes z) → ℂ) :
    let c := place e (circuit z)
    let x := (split e).symm (WithLp.toLp 2 (fun j => input z S (v j)))
    let y := (split e).symm (WithLp.toLp 2 (fun j => image z S (v j)))
    let ε := (denominator z:ℝ)⁻¹ * Real.sqrt (∑ j, ∑ i ∈ S, ‖v j i‖^2)
    ‖run c x - y‖ ≤ ε ∧ ‖run (dagger c) y - x‖ ≤ ε := by sorry

private theorem add_wires {m κ s g p : ℕ} (h : s+g ≤ m*p) (hb : bits m ≤ κ+1) :
    m * planeWidth κ + s + m * bits m + g + g ≤ m * (5*κ+1+2*p) := by
  have hw : planeWidth κ + bits m ≤ 5*κ+1 := by unfold planeWidth; omega
  have hi := Nat.mul_le_mul_left m hw
  rw [Nat.mul_add m (planeWidth κ) (bits m)] at hi
  rw [Nat.mul_add m (5*κ+1) (2*p),show m*(2*p) = 2*(m*p) by ring]
  omega

theorem resources :
    ∃ P, IsPolynomial P ∧ ∀ z, total z + (circuit z).length + (dagger (circuit z)).length ≤
      modes z * P (clock z) := by sorry

theorem tape_resources :
    ∃ P, IsPolynomial P ∧ ∀ z, total z + (circuit z).length + (dagger (circuit z)).length ≤
      modes z * P (parameters.encode z).length := by sorry

end FourierSchur.MainCount.Binary

end
end

-- Main Horner Supplied End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A supplied matrix also works with real occupation preparation,
vacuum preparation and the exact inverse of that preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6550
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Control
open MainShear (Family)
open MainCount (Driver)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat decode)
open ShearGatesDecode (sandwich lift)
open ShearEndJoint (State operator weights normalized restore conditional_norm weight_norm weight_ne)
open ShearEndEncoder (threshold)
open MainShearEnd (regSize widthAll SumWidth Applied programLayout placed prepareGate prepare_cost
  size_pos scratch simulate tested assemble assembled_output encode encode_norm)
open scoped Classical ShearGatesPhysical

variable {n p l t κ : ℕ} {τ c A L : ℝ} {R : Type} [Fintype R]
variable (F : Family τ)

def pad (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :=
  wires F hn hp hk d - regSize n p (2*κ)

theorem total (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    regSize n p (2*κ) + pad F hn hp hk d = wires F hn hp hk d := by sorry

def localGate (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d t : ℕ) :
    Circuit (widthAll n p κ t + pad F hn hp hk d) :=
  place (programLayout n p κ t _ (total F hn hp hk d)) (gates F hn hp hk d)

theorem localGate_run (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d t : ℕ) :
    Applied (κ:=κ) (a:=pad F hn hp hk d) (t:=t) (n:=n) (p:=p) (decode d)
      (localGate F hn hp hk d t) := by sorry

def cycle (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t + pad F hn hp hk d) :=
  sandwich (prepareGate n p κ t _ J) (localGate F hn hp hk d t)

theorem cycle_length (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    (cycle F hn hp hk d J).length = 2*J.length + (gates F hn hp hk d).length := by sorry

def packed (D : Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    Circuit (widthAll n p κ (scratch D n κ) + pad F hn hp hk d) :=
  cycle F hn hp hk d (D.encode (size_pos hn) hk)

attribute [local irreducible] MainShearEnd.encode localGate pad ShearGatesDecode.sandwich MainShearEnd.prepareGate
theorem coherent (D : Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ)) (U : Block n p → Mat n)
    (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r j, v r j ≠ 0 → ShearGates.Supplied κ d j (U j)) :
    let C := packed F D hn hp hk d
    let E := encode (R:=R) (n:=n) (p:=p) (l:=l) κ (scratch D n κ) (pad F hn hp hk d)
    ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
      ‖lift C (E v) - E (operator U v)‖ ≤ Real.exp (-A*L) ∧
      ‖lift (dagger C) (E (operator U v)) - E v‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Supplied Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two actual occupation calls and all their scratch bits fit the
same polynomial envelope as the supplied-matrix permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6150
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model ElementarySize
open MainShear (Family)
open MainCount (Driver)
open MainShearEnd (N B modes widthAll regSize SumWidth width_eq charge size_pos scratch)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)

variable {n p κ d t : ℕ} {τ : ℝ} {P : ℕ → ℕ} (F : Family τ)

def tariff (P : ℕ → ℕ) (z : ℕ) := 2*(z+2*P z)+⌈fee F⌉₊*z^6

theorem polynomial (hP : IsPolynomial P) : IsPolynomial (tariff F P) := by sorry

theorem amount (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    widthAll n p κ t + pad F hn hp hk d + (cycle F hn hp hk d J).length =
      B (modes n) + (t+2*J.length) + (wires F hn hp hk d + (gates F hn hp hk d).length) := by sorry

theorem cycle_cost (hτ : Rank.omega < τ) (hP : IsPolynomial P)
    (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (hd : d ≤ p) (hv : bits (modes n) ≤ κ+1)
    (J : Circuit (SumWidth n κ t)) (hc : t+J.length ≤ modes n * P κ) :
    ((widthAll n p κ t + pad F hn hp hk d + (cycle F hn hp hk d J).length:ℕ):ℝ) ≤
      (n:ℝ)^τ * (tariff F P (parameter n p κ):ℝ) := by sorry

theorem packed_cost (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ n p κ d (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ),
      d ≤ p → bits (modes n) ≤ κ+1 →
      ((widthAll n p κ (scratch D n κ) + pad F hn hp hk d +
        (packed F D hn hp hk d).length:ℕ):ℝ) ≤ (n:ℝ)^τ * (P (parameter n p κ):ℝ) := by sorry

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Supplied Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Gate printer for the supplied-matrix program with count preparation.
Positions are computed from the same row-major register layout as in
the exponential program. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6450
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform
open MainShear (Family)
open MainCount (Driver)
open MainShearEnd (modes controlWidth SumWidth widthAll B size_pos scratch scratch_fast
  width_fast sum_fast modes_fast difference_fast regSize_fast programLayout wire position
  position_fast)

variable {τ : ℝ} {f u e l b : ℕ → ℕ} (F : Family τ)

theorem pad_fast (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z) :
    Fast (fun z => pad F (hn z) (h₁ z) (hk z) (l z)) := by sorry

theorem localGate_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z) (hb : Fast b) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (b z) + pad F (hn z) (h₁ z) (hk z) (l z))
      (fun z => localGate F (hn z) (h₁ z) (hk z) (l z) (b z)) := by sorry

theorem cycle_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z) (hb : Fast b)
    {J : ∀ z, Circuit (SumWidth (f z) (e z) (b z))}
    (hj : Uniform parameters (fun z => SumWidth (f z) (e z) (b z)) J) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (b z) + pad F (hn z) (h₁ z) (hk z) (l z))
      (fun z => cycle F (hn z) (h₁ z) (hk z) (l z) (J z)) := by sorry

theorem packed_print (D : Driver) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z)
    (hv : ∀ z, LinearOccupationSort.bits (modes (f z)) ≤ e z+1) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (scratch D (f z) (e z)) +
        pad F (hn z) (h₁ z) (hk z) (l z))
      (fun z => packed F D (hn z) (h₁ z) (hk z) (l z)) := by sorry

end FourierSchur.MainHorner.Supplied

end
end
