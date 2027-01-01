import Reference.RowOperations.RowExtensionPrinterChain
import Reference.CircuitPrimitives.PermutationNetworkPair
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.PulseCircuits.RegisterLoadingCut
import Reference.CollectiveSwaps.Paths
import Reference.AlphabetCircuits.GridRequestTM
import Reference.PulseGeneration.Flag
import Reference.Recursion.Direct

-- Permutation Calls Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two changes in a halving round are actual ordered gates. The
direction bit selects a dagger and does not alter the device key. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open MainPhysical (Ordered PhysicalAction)
open RowHalvingPrint (explicitJ requestAt Token decode callCode state)
open RowHalvingScale (Input Call calls Valid)
open PermutationNetwork (Ready job runAt key recover)
open RecursiveCompiler (Maps)
open RowEncoding (Lock label)
open InitLaunch (Domain)
variable {L M r v t K e N A i d : ℕ} {T V : Machine} {lib : Library}
  {a : Call} {x : Token} {θ ε : ℝ}

theorem supplied (hT : Ordered V T t K e) (hn : K ≤ N)
    (h : Input L M r v) (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    let c := T (key N (recover L r v a))
    c.1 ≤ M*N^e ∧ PhysicalAction c M a.change.alphabet a.change.limit
      (Real.exp (-Real.pi*a.z)) (Real.exp (-(N:ℝ))) := by sorry

theorem on_state {c : PermutationNetwork.Device} (hd : 2 ≤ d) (hr : r ≤ d)
    (h : PhysicalAction c M d v θ ε) (y : Domain M r v) :
    Maps c (state hd hr 1 y) (state hd hr θ y) ε := by sorry

theorem signed_call (T : Machine) (L a : ℕ) (x : Token) :
    let c := Rows.directed (T (key (L^2) x)) x.1.2.2.2
    Billed (Extended (Lock T)) c.2 0 [label L (x,a)] := by sorry

theorem billed_at (T : Machine) (L M r v A i : ℕ) :
    Billed (Extended (Lock T)) (runAt T (job L M r v A i)).2 0
      [label L (requestAt L M r v (explicitJ L M r A) i,A)] := by sorry

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Line
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the successive pairs on one common register bank. The last
width is counted twice so that the index used on *all* binary inputs is
bounded by the same sum, including the formal empty range. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Line
open Model SmallUniform InteractionLayerNext QueryPhysical
open EffectiveLibraryBits A2TM
open RecursiveCompiler (Maps)

abbrev UnitGate := Σ n, Circuit n
abbrev Table := ℕ → UnitGate
def select (k : ℕ → ℕ) (q i : ℕ) := Nat.pair q (min i (k q - 1))
def room (k : ℕ → ℕ) (U : Table) (q : ℕ) :=
  ((List.range (k q + 1)).map (fun i => (U (select k q i)).1)).sum

variable {k : ℕ → ℕ} {U : Table} {q i j : ℕ}

theorem at_index (hi : i < k q) : select k q i = Nat.pair q i := by sorry

theorem fits (k : ℕ → ℕ) (U : Table) (q i : ℕ) :
    (U (select k q i)).1 ≤ room k U q := by sorry

theorem room_bound {W : ℕ} (hk : 0 < k q)
    (h : ∀ i < k q, (U (Nat.pair q i)).1 ≤ W) :
    room k U q ≤ (k q + 1)*W := by sorry

def row (k : ℕ → ℕ) (U : Table) (q i : ℕ) : Circuit (room k U q) :=
  widen (fits k U q i) (U (select k q i)).2

def build (k : ℕ → ℕ) (U : Table) (q : ℕ) : UnitGate :=
  ⟨room k U q,(List.range (k q)).flatMap (row k U q)⟩

theorem select_fast {α : Type} [Data α] {a b : α → ℕ}
    (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    Fast (fun z => select k (a z) (b z)) := by sorry

theorem room_fast (hk : Small k) (hu : Printed U) : Fast (room k U) := by sorry

theorem printed (hk : Small k) (hu : Printed U) (hn : ∀ z, 1 ≤ (U z).2.length) :
    Printed (build k U) := by sorry

theorem row_bill {lib : Library} {g : ℕ} {s : List ℕ} (hi : i < k q)
    (h : Billed (Extended lib) (U (Nat.pair q i)).2 g s) :
    Billed (Extended lib) (row k U q i) g s := by sorry

theorem billed {lib : Library} {g : ℕ} {s : ℕ → List ℕ}
    (h : ∀ i < k q, ∃ a ≤ g, Billed (Extended lib) (U (Nat.pair q i)).2 a (s i)) :
    ∃ a ≤ k q*g, Billed (Extended lib) (build k U q).2 a ((List.range (k q)).flatMap s) := by sorry

end FourierSchur.PermutationCalls.Line

end
end

-- Permutation Calls Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One actual halving round. The paid alphabet changes bracket the
sole ordinary instruction, a reversible removal of the high letter bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model SmallUniform QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open RowHalvingPrint (explicitJ level initialWidth requestAt bridgeKey)
open PermutationNetwork (job runAt jump)
open RowEncoding (Lock label)
open EffectiveLibraryBits A2TM

def axis (L M r A i : ℕ) := level L r (explicitJ L M r A) i
def step (T : Machine) (L M r v A i : ℕ) :=
  chain (runAt T (job L M r v A (2*i))) (chain
    (jump (bridgeKey M (axis L M r A i))) (runAt T (job L M r v A (2*i+1))))

def ticks (q : ℕ) :=
  explicitJ (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 (Nat.clog 2 q.unpair.1.unpair.2)

def selectStep (T : Machine) (z : ℕ) :=
  let q := z.unpair.1
  step T (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.1
    (Nat.clog 2 q.unpair.1.unpair.2) z.unpair.2

def loop (T : Machine) : Machine := Line.build ticks (selectStep T)

theorem ticks_job (L M r v A j : ℕ) : ticks (job L M r v A j) = explicitJ L M r A := by sorry

theorem at_job (T : Machine) (L M r v A j i : ℕ) :
    selectStep T (Nat.pair (job L M r v A j) i) = step T L M r v A i := by sorry

theorem ticks_small : Small ticks := by sorry

theorem axis_fast {l m u a i : ℕ → ℕ} (hl : Small l) (hm : Fast m)
    (hu : Fast u) (ha : Small a) (hi : Fast i) :
    Fast (fun z => axis (l z) (m z) (u z) (a z) (i z)) := by sorry

theorem selected {T : Machine} (ht : Printed T) : Printed (selectStep T) := by sorry

theorem occupied (T : Machine) (L M r v A i : ℕ) :
    1 ≤ (step T L M r v A i).2.length := by sorry

theorem loop_printed {T : Machine} (ht : Printed T) : Printed (loop T) := by sorry

def names (L M r v A i : ℕ) :=
  [label L (requestAt L M r v (explicitJ L M r A) (2*i),A),
   label L (requestAt L M r v (explicitJ L M r A) (2*i+1),A)]

theorem chain_paid {lib : Library} {u v : Line.UnitGate} {a b : ℕ} {s t : List ℕ}
    (h : Billed (Extended lib) u.2 a s) (g : Billed (Extended lib) v.2 b t) :
    Billed (Extended lib) (chain u v).2 (a+b) (s++t) := by sorry

theorem step_bill (T : Machine) (L M r v A i : ℕ) :
    Billed (Extended (Lock T)) (step T L M r v A i).2
      (jump (bridgeKey M (axis L M r A i))).2.length (names L M r v A i) := by sorry

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Round Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical round starts and ends at deformation one. No residual
letter register is kept after the packed shrink. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open MainPhysical (Ordered PhysicalAction)
open RowHalvingPrint (explicitJ state initialWidth bridgeKey)
open RowHalvingScale (Input Call calls base)
open PermutationNetwork (Ready job runAt jump)
open RecursiveCompiler (Maps)
open RowRecursionPrice (tolerance)
open InitLaunch (Domain)
open InitCapacity (factor)
variable {L M r v t K e A i d d' : ℕ} {T V : Machine} {lib : Library} {B : ℝ}

def slotWidth (L M r A e : ℕ) :=
  max (M*(L^2)^e) (12*M*(initialWidth L M r A+1))

def regular (V : Machine) (lib : Library) (t L M r v A : ℕ) :=
  ∀ c ∈ calls L M r v (explicitJ L M r A), Ready V lib t (L^2) M c

theorem select_run {X : Type} {m n : ℕ} {u : PermutationNetwork.Device}
    {x : X → Space m} {y : X → Space n} {ε : ℝ}
    (h : PermutationNetwork.Runs u x y ε) (z : X) : Maps u (x z) (y z) ε := by sorry

theorem pasted {X U Y : RecursiveCompiler.Cell} {m n a b : ℕ}
    {x : Space m} {z : Space n} {w : Space a} {y : Space b} {δ ε : ℝ}
    (i : Maps X x z δ) (j : Maps U z w ε) (k : Maps Y y w δ) (q : δ ≤ ε) :
    Maps (chain (Rows.directed X false) (chain U (Rows.directed Y true))) x y (3*ε) := by sorry

theorem round_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hi : i < explicitJ L M r A) :
    let j := axis L M r A i
    let z := step T L M r v A i
    z.1 ≤ slotWidth L M r A e ∧
    (jump (bridgeKey M j)).2.length ≤ 48*M*(initialWidth L M r A+1) ∧
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j, ∀ y : Domain M r v,
      Maps z (state (by omega : 2 ≤ 2*j) (by omega) 1 y)
        (state hj hr 1 y) (3*tolerance A L) := by sorry

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Line Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Accumulated norm error at each prefix of the common-bank driver.
The intermediate words may have different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PermutationCalls.Line
open Model SmallUniform
open RecursiveCompiler (Maps)
variable {k : ℕ → ℕ} {U : Table} {q i n m : ℕ} {ε : ℝ}

theorem row_maps {x : Space n} {y : Space m} (hi : i < k q)
    (h : Maps (U (Nat.pair q i)) x y ε) :
    Maps ⟨room k U q,row k U q i⟩ x y ε := by sorry

theorem maps {w : ℕ → ℕ} (x : ∀ i, Space (w i)) (hk : 0 < k q)
    (h : ∀ i < k q, Maps (U (Nat.pair q i)) (x i) (x (i+1)) ε) :
    Maps (build k U q) (x 0) (x (k q)) ((k q:ℝ)*ε) := by sorry

end FourierSchur.PermutationCalls.Line

end
end

-- Permutation Calls Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete physical halving loop, at a single binary address.
Its bill counts the two real T gates per round, in execution order,
and only the intervening packed converters as ordinary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state initialWidth requestAt pairBits)
open RowHalvingScale (Input base)
open PermutationNetwork (job)
open RecursiveCompiler (Maps)
open RowRecursionPrice (tolerance)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i d d' : ℕ} {T V : Machine} {lib : Library} {B : ℝ}

theorem positive_depth (h : Input L M r v) (A : ℕ) : 0 < explicitJ L M r A := by sorry

def charge (L M r A : ℕ) := explicitJ L M r A * (48*M*(initialWidth L M r A+1))
def width (L M r A e : ℕ) := (explicitJ L M r A+1)*slotWidth L M r A e
def loss (L M r A : ℕ) := (explicitJ L M r A:ℝ)*(3*tolerance A L)
def transcript (L M r v A : ℕ) :=
  (List.range (2*explicitJ L M r A)).map
    (fun i => label L (requestAt L M r v (explicitJ L M r A) i,A))

theorem pairs (L M r v A : ℕ) :
    (List.range (explicitJ L M r A)).flatMap (names L M r v A) = transcript L M r v A := by sorry

def point (h : Input L M r v) (y : Domain M r v) (J i : ℕ) :
    Space (pairBits M (size (base L r) (J-i))) :=
  state ((RowHalvingScale.data h).2.2.1.trans ((Nat.le_add_right _ _).trans
    (RowHalving.base_le ..))) ((Nat.le_add_right _ _).trans (RowHalving.base_le ..)) 1 y

theorem at_step (h : Input L M r v) (y : Domain M r v) {J : ℕ} (hi : i < J)
    (hu : d = 2*size (base L r) (J-(i+1))) (hd : 2 ≤ d) (hr : r ≤ d)
    {w : ℕ} {b : Space w} {c : Line.UnitGate} {ε : ℝ} :
    Maps c (state hd hr 1 y) b ε → Maps c (point h y J i) b ε := by sorry

theorem at_zero (h : Input L M r v) (y : Domain M r v) (J : ℕ)
    (hd : 2 ≤ base L r) (hr : r ≤ base L r)
    {n : ℕ} {b : Space n} {c : Line.UnitGate} {ε : ℝ} :
    Maps c b (point h y J J) ε → Maps c b (state hd hr 1 y) ε := by sorry

theorem loop_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) (j : ℕ) :
    let z := loop T (job L M r v A j)
    let J := explicitJ L M r A
    let hr : r ≤ base L r := Nat.le_add_right _ _
    let hd : 2 ≤ base L r := (RowHalvingScale.data h).2.2.1.trans hr
    z.1 ≤ width L M r A e ∧
    (∃ g ≤ charge L M r A, Billed (Extended (Lock T)) z.2 g (transcript L M r v A)) ∧
    ∀ y : Domain M r v, Maps z
      (state (hd.trans (RowHalving.base_le _ J)) (hr.trans (RowHalving.base_le _ J)) 1 y)
      (state hd hr 1 y) (loss L M r A) := by sorry

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The last two pairs use the same ordered alphabet supplier as the
halving loop. Their bounds and address are derived from the original
schedule. The two child encoders are inserted between these pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

def highRows (L r : ℕ) := 2*delta L r + (base L r-r)

def machine (U T E F : Machine) (z : ℕ) :=
  chain (U z) (chain (loop T z) (inverseEnd T E F z))

theorem printed (hu : Printed U) (ht : Printed T) (he : Printed E) (hf : Printed F) :
    Printed (machine U T E F) := by sorry

theorem closing (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) :
    let N := L^2
    (M:ℝ) ≤ Real.exp N ∧ ((base L r+v:ℕ):ℝ) ≤ Real.exp N ∧
    ∃ G R ε, G ≤ N^t ∧ Installed V lib N M (base L r+v) G R ε := by sorry

theorem shift_domain {d s : ℕ} {u : Line.UnitGate} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (he : d = r) (hw : s = base L r) (hr : d ≤ s)
    (f : ∀ y : Domain M d v, Maps u (state hs hr 1 y) (permuted hd y) ε) :
    ∀ hx : 2 ≤ r, ∀ y : Domain M r v, Maps u
      (state (hx.trans (Nat.le_add_right r (delta L r))) (Nat.le_add_right _ _) 1 y)
      (permuted hx y) ε := by sorry

theorem terminal (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (E F : Machine) (i : ℕ) :
    let z := job L M r v A i
    let d := 2*delta L r
    let c := highRows L r
    let w := RowRecursionPrice.width M r v
    let hr := (RowHalvingScale.data h).2.2.1
    let hd : 1 ≤ d := (by have := (RowHalvingScale.data h).2.2.2.2.2.1; unfold d; omega)
    let hc : 1 ≤ c := by unfold c highRows; unfold d at hd; omega
    Enc (E z) (RowRecursionChild.cap M c w) c w hc η →
    Enc (F z) (boundary L M r v) d w hd ζ →
    ∀ y : Domain M r v, Maps (inverseEnd T E F z)
      (state (hr.trans (Nat.le_add_right r (delta L r))) (Nat.le_add_right _ _) 1 y)
      (permuted hr y) (6*tolerance A L + (η+ζ)) := by sorry

end FourierSchur.PermutationCalls

end
end
