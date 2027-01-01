import Reference.Recursion.RecursiveTransformMixed
import Reference.Recursion.PermutationCallsBill

-- Signed Transposition Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological pricing with the actual locks, including the two ordinary signed circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits

open scoped Classical
variable {n M d v : ℕ}

open TransformReduction (Machine Box)
open PermutationNetwork (job)
open InteractionLayerNext.Rows (directed)
open PermutationCalls (Budget)
open RecursiveCompiler (amount)
variable {L r w A i : ℕ} {T E V : Machine} {l j k : List ℕ} {X Y Z : ℕ}

theorem tableaux_amount (L M r w A i : ℕ) :
    amount (tableaux (job L M r w A i)) ≤ SignPost.cost M := by sorry

theorem images_amount (L M r w A i : ℕ) :
    amount (images (job L M r w A i)) ≤ SignSort.preCost M := by sorry

theorem steps_budget (L M r w A i : ℕ) {e a b : Box}
    (he : Budget T e l X) (ha : Budget T a j Y) (hb : Budget T b k Z) :
    Budget T (steps (job L M r w A i) e a b) (l++j.reverse++k)
      (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) := by sorry

theorem turn_budget (he : Budget T (E (job L M w r A i)) l X)
    (ha : Budget T (V (job L M w r A i)) j Y)
    (hb : Budget T (V (job L M r w A i)) k Z) :
    Budget T (turn E V (job L M r w A i)) (l++j.reverse++k)
      (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) := by sorry

theorem turn_budget_reverse (he : Budget T (E (job L M w r A i)) l X)
    (ha : Budget T (V (job L M w r A i)) j Y)
    (hb : Budget T (V (job L M r w A i)) k Z) :
    Budget T (directed (turn E V (job L M r w A i)) true) (l++j.reverse++k).reverse
      (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) := by sorry

end FourierSchur.SignedTransposition

end
end

-- Recursive Transform Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct Fourier calls now count as ordinary gates. Each shift call
uses the certified tensor sequence for its own ticket and direction. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance)
open Model QueryPhysical
open TransformReduction (Machine Box data widths actual)
open RowCircuitGenerator (clock valid lineGate block natural restore entries)
open SmallUniform (widen)
variable {T V : Machine} {lib : Library} {ts : Ticket → List ℕ}
  {K e N : ℕ} {b : Bool} {x : Instance}

def amountDue (L e : ℕ) (z : Cell) :=
  if z.2.1 then rawAmount (input L z) else
    (RowHalvingPrint.decode z.2.2.2.2.2.1).change.cap * ((L^2)^e)

theorem put_bill {u : Box} (b : Bool) (h : u.1 ≤ N) :
    ∃ g ≤ amountAt u, Billed (Extended lib) (put N b u) g [] := by sorry

theorem piece_bill (z : Cell) (hf : (fork T (switch L z).1).1 ≤ N)
    (ht : ∀ t ∈ finish z, actual V T lib L e t.2 (ts t.2)) :
    ∃ g ≤ amountDue L e z,
      Billed (Extended lib) (lineGate (data (fork T)) N (switch L z)) g
        ((finish z).flatMap (segment ts)) := by sorry

theorem block_bill (xs : List Cell)
    (h : ∀ z ∈ xs, (fork T (switch L z).1).1 ≤ N)
    (ht : ∀ t ∈ xs.flatMap finish, actual V T lib L e t.2 (ts t.2)) :
    ∃ g ≤ (xs.map (amountDue L e)).sum,
      Billed (Extended lib) (block (data (fork T)) N (xs.map (switch L))) g
        ((xs.flatMap finish).flatMap (segment ts)) := by sorry

def amountFor (L e : ℕ) (t : Ticket) :=
  (RowHalvingPrint.decode t.1).change.cap * ((L^2)^e)

theorem due_split (L e : ℕ) (xs : List Cell) :
    (xs.map (amountDue L e)).sum =
    (((showAll tickets xs).map (directInput L)).map rawAmount).sum +
    (((xs.flatMap finish).map Prod.snd).map (amountFor L e)).sum := by sorry

theorem payment (hx : valid x) (hp : (RowEncoding.names K x b).Perm (RowEncoding.markers K x))
    (ht : ∀ t ∈ (entries K x).vals, actual V T lib (clock K x) e t (ts t)) :
    ∃ g ≤ RowCircuitGenerator.directVolume K x +
        (((entries K x).vals.map (amountFor (clock K x) e)).sum),
      Billed (Extended lib) (interleaved T K b x) (2*natural x+g)
        (RowEncoding.script K x ts b) := by sorry

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Small
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The common binary generator already implements both actions at a
direct root, on the same gate list as the charged pair of idle gates.
The local cut predicate is arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance params)
open Model
open TransformReduction (Machine)
open RowCircuitGenerator (clock depth natural valid eps padding padding_size)
open SmallUniform (PacketBoth)
variable {K : ℕ} {x : Instance}

def root (x : Instance) : Cell := (false,request x.1 (RowCircuitGenerator.width x) 1)

theorem direct_program (hx : valid x) (hs : x.1 ≤ ((clock K x)^5)^4) :
    (program K x true).vals = [root x] := by sorry

theorem pad (T : Machine) (K : ℕ) (x : Instance) :
    SmallCycleControl.registers 0 ≤ span T K true x := by sorry

theorem direct_circuit (T : Machine) (hx : valid x) (hs : x.1 ≤ ((clock K x)^5)^4) :
    interleaved T K true x =
      padding (pad T K x) x.1 ++ piece T K true x (root x) := by sorry

theorem pad_packet {N n : ℕ} {C : Circuit N} {hn : SchurSlice.W n ≤ N}
    {G δ : ℝ} (b : SmallCycleControl.registers 0 ≤ N) (k : ℕ) (h : PacketBoth hn C G δ) :
    PacketBoth hn (padding b k ++ C) (2*k+G) δ := by sorry

theorem direct_both (T : Machine) :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
    x.1 ≤ ((clock K x)^5)^4 → ∃ h : SchurSlice.W x.1 ≤ span T K true x,
      PacketBoth h (interleaved T K true x)
        (2*x.1+(x.1:ℝ)*J*(clock K x:ℝ)^e) (eps x) := by sorry

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Placement on the printed common register. The block associated
to each leaf is literally the three displayed gate lists inside the
public machine, with no intervening gates. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open Model
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (Address clock traversal valid den lineGate)
open RecursionNodePrint (Record)
open RecursionNode (Site program)
open SmallUniform (rootFit rootQFT rootWidth widen PacketBoth)
open TransformReduction (data widths)
variable {K d v L N n : ℕ} {x : Instance} {r : Record}

abbrev board (K : ℕ) (x : Instance) := Terminal.Serial.width bank (agenda K) x

theorem slice (hx : valid x) (hr : r ∈ (traversal K x).vals)
    (hq : Site.leaf d v ∈ program (clock K x) r.1 r.2.1) :
    ∃ a b, agenda K x = a ++ plan (clock K x) (d*v) v ++ b := by sorry

theorem three_slots (T : TransformReduction.Machine) (j k : ℕ) (h : widths T j ≤ N) :
    let c := widen h (data T j)
    RowCircuitGenerator.block (data T) N [(j,true,k),(j,false,k),(j,true,k)] =
      dagger c ++ c ++ dagger c := by sorry

theorem triple_gates (h : rootWidth (n,v,den L) ≤ N) :
    let c := widen h (rootQFT (n,v,den L))
    RowCircuitGenerator.block (data bank) N (plan L n v) = dagger c ++ c ++ dagger c := by sorry

def Located (K : ℕ) (x : Instance) (z : Instance) (G δ : ℝ) :=
  ∃ h : rootWidth z ≤ board K x,
    let c := widen h (rootQFT z)
    PacketBoth ((rootFit z).trans h) c G δ ∧
    ∃ a b : Circuit (board K x),
      Terminal.Serial.calls bank (agenda K) x = a ++ (dagger c ++ c ++ dagger c) ++ b

theorem locate {G δ : ℝ} (hx : valid x) (hr : r ∈ (traversal K x).vals)
    (hq : Site.leaf d v ∈ program (clock K x) r.1 r.2.1)
    (hp : PacketBoth (rootFit (d*v,v,den (clock K x)))
      (rootQFT (d*v,v,den (clock K x))) G δ) :
    Located K x (d*v,v,den (clock K x)) G δ := by sorry

theorem placed :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ r ∈ (traversal K x).vals, ∀ d v, Site.leaf d v ∈ program (clock K x) r.1 r.2.1 →
        Located K x (d*v,v,den (clock K x)) ((d*v:ℕ)*J*(clock K x:ℝ)^e)
          (Real.exp (-(((r.2.2.1+7:ℕ):ℝ)*clock K x))/80) := by sorry

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1 signed branch with the actual Algorithm 5.3 circuits on both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits

open scoped Classical
variable {n M d v : ℕ}

open TransformReduction (Machine)
open PermutationNetwork (job)
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (directed)
open PermutationCalls (Budget action machine printed Children Prepared ledger overhead after regular)
open RowHalvingScale (Input)
open MainPhysical (Ordered)
open QueryPhysical (Library)
open RecursiveCompiler (amount)
open RecursiveCompiler.Direct (Enc)
open InitCapacity (factor)
open RowRecursionPrice (tolerance)
variable {L t K e A i : ℕ} {T U V E P Q : Machine} {B δ : ℝ} {lib : Library}
    {l j₁ j₂ k₁ k₂ : List ℕ} {X Y₁ Y₂ Z₁ Z₂ : ℕ}

def signed (E U T P Q : Machine) := turn E (machine U T P Q)

theorem signed_print (he : Printed E) (hu : Printed U) (ht : Printed T)
    (hp : Printed P) (hq : Printed Q) :
    Printed (signed E U T P Q) := by sorry

/-- Both actual halvings, both terminal inverse extensions and both
initializers act at the printed keys. The two recursive pairs of children
stay inside their respective calls, including for the adjoint. -/
theorem compiled
    (he : Printed E) (hu : Printed U) (ht : Printed T) (hp : Printed P) (hq : Printed Q)
    (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h₁ : Input L M v d) (h₂ : Input L M d v)
    (ha : ((d*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ))
    (hs₁ : regular V lib t L M v d A) (hs₂ : regular V lib t L M d v A)
    (hA : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hd : 2 ≤ d) (hv : 2 ≤ v) :
    let z := job L M v d A i
    let w := job L M d v A i
    let ε := Real.exp (-(A:ℝ)*L)
    let η := tolerance A L
    let C := signed E U T P Q
    let keys := l ++ (after L M v d A j₁ j₂).reverse ++ after L M d v A k₁ k₂
    let fee := X + (amount (U z) + Y₁ + Y₂ + overhead L M v A e) +
      (amount (U w) + Z₁ + Z₂ + overhead L M d A e) + (SignPost.cost M + SignSort.preCost M)
    Enc (E z) M v d (by omega) δ →
    Prepared (U z) h₁ A (ε/2) → Prepared (U w) h₂ A (ε/2) →
    Children (P z) (Q z) h₁ η η → Children (P w) (Q w) h₂ η η →
    Budget T (E z) l X → Budget T (P z) j₁ Y₁ → Budget T (Q z) j₂ Y₂ →
    Budget T (P w) k₁ Z₁ → Budget T (Q w) k₂ Z₂ →
    Printed C ∧ Enc (C w) M d v (by omega) (δ+ε+ε) ∧
      Budget T (C w) keys fee ∧ Budget T (directed (C w) true) keys.reverse fee := by sorry

end FourierSchur.SignedTransposition

end
end
