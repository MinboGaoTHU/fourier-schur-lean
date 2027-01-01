import Reference.CircuitAssembly.Budget
import Reference.Workspace.Core
import Reference.Encodings.RectCreateRoute
import Reference.AlphabetCircuits.DensePair
import Reference.ExteriorPowers.WireOperations
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Workspace.Ledger

-- Main Xor Stack Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One frame of the recursion. The formula for the gate string separates
a prologue, two sweeps interleaved with their merge, and an epilogue. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

variable {m p : ℕ}

def hit (F : Map n m) (N : ℕ) (z : Loc) : Circuit N :=
  issue F N z.a z.b z.c

def ok (F : Map n m) (N : ℕ) (z : Loc) : Prop :=
  Windows N z.a n z.b m z.c F.scratch

def start (F : Map n p) (N : ℕ) (z : Loc) : Circuit N :=
  issue F N z.a z.c (z.c+p)

def mergeOut (P : ℕ) (G : Map p m) (N : ℕ) (z : Loc) : Circuit N :=
  issue G N (z.c+P) z.b (z.c+P+p)

def fetch (Q : ℕ) (D : Map p n) (N : ℕ) (z : Loc) : Circuit N :=
  issue D N z.c (z.c+p+Q) (z.c+p+Q+n)

theorem unroll (hR : 0<R) (P : Map n (R*m + R*m)) (Q : Map (R*m) p)
    (D : Fin R → Map (R*m + R*m) (m+m)) (X : Map (m+m) m) (N : ℕ) (z : Loc)
    (h : ok ((Q.comp (Map.repeatPair hR (fun i => X.comp (D i)))).comp P) N z) :
    (∀ i : Fin R, ok X N (child z.c R m i.val)) ∧
    hit ((Q.comp (Map.repeatPair hR (fun i => X.comp (D i)))).comp P) N z =
      start P N z ++
        (let s := (List.finRange R).flatMap fun i =>
           fetch (R*m) (D i) N z ++ hit X N (child z.c R m i.val) ++ fetch (R*m) (D i) N z
         s ++ mergeOut (R*m+R*m) Q N z ++ s) ++ start P N z := by sorry

variable (hR : 0<R) (M : ℕ → ℕ → ℕ)
  (base : ∀ {w : ℕ}, 0<w → Map (M w 0 + M w 0) (M w 0))
  (pre : ∀ {w : ℕ}, 0<w → ∀ k, Map (M w (k+1) + M w (k+1)) (R*M w k + R*M w k))
  (post : ∀ {w : ℕ}, 0<w → ∀ k, Map (R*M w k) (M w (k+1)))
  (read : ∀ {w : ℕ}, 0<w → ∀ k, Fin R → Map (R*M w k + R*M w k) (M w k + M w k))

def words (hw : 0<w) (N : ℕ) (top : Loc) (d : ℕ) : Words (Gate N) where
  leaf x := hit (base hw) N (addr M R w top d 0 x)
  before k x r :=
    let z := addr M R w top d (k+1) x
    ((if r=0 then start (pre hw k) N z else []) ++
      (if r=R then mergeOut (R*M w k + R*M w k) (post hw k) N z else [])) ++
        fetch (R*M w k) (read hw k (slot hR r)) N z
  after k x r :=
    let z := addr M R w top d (k+1) x
    fetch (R*M w k) (read hw k (slot hR r)) N z ++
      if r+1=2*R then start (pre hw k) N z else []

variable {top : Loc} {d : ℕ}

theorem ok_at (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top)
    (hk : k≤d) : ∀ x, ok (step hR M base pre post read hw k) N (addr M R w top d k x) := by sorry

theorem walk (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top)
    (hk : k≤d) (x : ℕ) :
    (words hR M base pre post read hw N top d).tree (2*R) k x =
      hit (step hR M base pre post read hw k) N (addr M R w top d k x) := by sorry

theorem flat (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top) :
    (List.range ((2*R)^d)).flatMap ((words hR M base pre post read hw N top d).row (2*R) d)
    = (step hR M base pre post read hw d).gates ht := by sorry

theorem space (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top)
    (hp : ∀ {u a b c : ℕ} (h : Windows u a (M w 0+M w 0) b (M w 0) c (base hw).scratch),
      0<((base hw).gates h).length) :
    (2*R)^d ≤ ((List.range ((2*R)^d)).flatMap
      ((words hR M base pre post read hw N top d).row (2*R) d)).length := by sorry

end FourierSchur.MainXor.Stack

end
end

-- Main Xor Stack Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compilation of a recursive XOR routine. All addresses are computed
from the original binary parameters and the current depth and branch.
In particular, child printers require no table of the previous calls. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

structure Located (z : ℕ → Loc) : Prop where
  a : Fast (fun q => (z q).a)
  b : Fast (fun q => (z q).b)
  c : Fast (fun q => (z q).c)

theorem Located.comp {z : ℕ → Loc} (h : Located z) (hu : Fast A) :
    Located (fun q => z (A q)) := by sorry

theorem choose_loc {z y : ℕ → Loc} (hz : Located z) (hy : Located y)
    (ha : Fast A) (hb : Fast B) :
    Located (fun q => if A q=B q then z q else y q) := by sorry

theorem child_loc {g r : ℕ → ℕ} (R : ℕ) (hc : Fast C) (hg : Fast g) (hr : Fast r) :
    Located (fun q => child (C q) R (g q) (r q)) := by sorry

theorem addr_loc (R : ℕ) (M : ℕ → ℕ → ℕ)
    (hM : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => M (g q) (l q)))
    (ho : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => off M R (g q) (l q)))
    {g l x : ℕ → ℕ} {z : ℕ → Loc} (hz : Located z)
    (hg : Fast g) (hK : A2TM.Small K) (hl : A2TM.Small l) (hx : Fast x) :
    Located (fun q => addr M R (g q) (z q) (K q) (l q) (x q)) := by sorry

variable (hR : 0<R) (M : ℕ → ℕ → ℕ)
  (base : ∀ {w : ℕ}, 0<w → Map (M w 0 + M w 0) (M w 0))
  (pre : ∀ {w : ℕ}, 0<w → ∀ k, Map (M w (k+1) + M w (k+1)) (R*M w k + R*M w k))
  (post : ∀ {w : ℕ}, 0<w → ∀ k, Map (R*M w k) (M w (k+1)))
  (read : ∀ {w : ℕ}, 0<w → ∀ k, Fin R → Map (R*M w k + R*M w k) (M w k + M w k))

variable
  (hM : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => M (g q) (l q)))
  (ho : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => off M R (g q) (l q)))
  (hs : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    Fast (fun q => (step hR M base pre post read (hw q) (l q)).scratch))
  (hb : ∀ {g : ℕ → ℕ}, Fast g → ∀ hw : ∀ q, 0<g q,
    Printed (fun q => base (hw q)))
  (hp : ∀ {g l : ℕ → ℕ}, A2TM.Small g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    Printed (fun q => pre (hw q) (l q)))
  (hm : ∀ {g l : ℕ → ℕ}, A2TM.Small g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    Printed (fun q => post (hw q) (l q)))
  (hr : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    ∀ {r : ℕ → Fin R}, Fast (fun q => (r q).val) →
    Printed (fun q => read (hw q) (l q) (r q)))
  (hpos : ∀ {w : ℕ} (hw : 0<w) {N a b c : ℕ}
    (h : Windows N a (M w 0+M w 0) b (M w 0) c (base hw).scratch),
    0<((base hw).gates h).length)

include hM ho hb hp hm hr in
theorem emit_frames {g : ℕ → ℕ} (hg : A2TM.Small g) (hK : A2TM.Small K) (hw : ∀ q, 0<g q)
    {z : ℕ → Loc} (hW : Fast W) (hz : Located z) :
    Generated (fun i => words hR M base pre post read (hw i) (W i) (z i) (K i)) := by sorry

include hM ho hs hb hp hm hr hpos in
theorem printed {g l : ℕ → ℕ} (hg : A2TM.Small g) (hl : A2TM.Small l) (hw : ∀ q, 0<g q) :
    Printed (fun q => step hR M base pre post read (hw q) (l q)) := by sorry

end FourierSchur.MainXor.Stack

end
end

-- Main Tensor Live Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialization of the MainSwap address order to distinct labels.
Multiplicities disappear before ranking, so the new rank is bounded by
the number of used addresses. The first k wires retain their old names. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live

open Model Model.Generation Control
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {xs : List ℕ}

theorem named (g : Gate n) (hg : g ∈ U) (i : Fin g.active) :
    (g.wires (.inl i)).val ∈ labels U := by sorry

def rank (xs : List ℕ) (i : ℕ) := (xs.filter (fun x => decide (x < i))).length

theorem rank_mono (xs : List ℕ) (h : i ≤ j) : rank xs i ≤ rank xs j := by sorry

theorem rank_strict (h : i < j) (hi : i ∈ xs) : rank xs i < rank xs j := by sorry

theorem rank_lt (hi : i ∈ xs) : rank xs i < xs.length := by sorry

theorem rank_injective (hi : i ∈ xs) (hj : j ∈ xs) (h : rank xs i = rank xs j) : i = j := by sorry

def position (k : ℕ) (xs : List ℕ) (i : ℕ) :=
  if i < k then i else k + rank xs i

def active (k : ℕ) (xs : List ℕ) (i : ℕ) := i < k ∨ i ∈ xs

theorem position_inj (hi : active k xs i) (hj : active k xs j)
    (h : position k xs i = position k xs j) : i = j := by sorry

def locate (n k : ℕ) (xs : List ℕ) (j : ℕ) :=
  ∃ i : Fin n, active k xs i.val ∧ position k xs i.val = j

def liftName (n k : ℕ) (xs : List ℕ) (j : Fin m) : Fin (n+m) :=
  if h : locate n k xs j.val then Fin.castAdd m h.choose else Fin.natAdd n j

theorem lift_value (i : Fin n) (j : Fin m) (hi : active k xs i.val)
    (h : position k xs i.val = j.val) :
    liftName n k xs j = Fin.castAdd m i := by sorry

theorem lift_injective (n k : ℕ) (xs : List ℕ) :
    Function.Injective (liftName (m:=m) n k xs) := by sorry

def embed (U : Circuit n) (k m : ℕ) := place (flat n (k+m)) U

inductive Redirect (f : ℕ → ℕ) : Gate n → Gate m → Prop
  | gate {s d b : ℕ} (h : s = 1 ∨ s = 2) (u : Layout n s d) (v : Layout m s b)
      (A : UnitaryOn s) (hw : ∀ i, (v (.inl i)).val = f (u (.inl i)).val) :
      Redirect f ⟨s,h,d,u,A⟩ ⟨s,h,b,v,A⟩

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Repack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert the public binary parameter to the canonical diagonal query
and return to public input after replacing the wires. In both passes
the matrix precision string is copied intact. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters query_eq)
open FourierSchur.Uniform (Instance params)
variable {w : Instance → ℕ} {U : ∀ x, Circuit (w x)}

theorem repack
    (h : Generation.Uniform parameters (fun j => w (callParse j)) (fun j => U (callParse j))) :
    Generation.Uniform params w U := by sorry

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem by_index (z : ℕ → Instance) (h : Generation.Uniform params w U)
    (hz : Fast (fun i => callKey (z i))) :
    Generation.Uniform parameters (fun i => w (z i)) (fun i => U (z i)) := by sorry

theorem normalize (h : Generation.Uniform params w U) :
    Generation.Uniform parameters (fun j => w (canonical (callParse j)))
      (fun j => U (canonical (callParse j))) := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Realize the new wire names in a common register, one gate at a time.
The two actual evolutions agree there, including their relative phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation Control PulseCompact ShuffleLift NandCompiler
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)}

def Indexed (k : ℕ) (U : Circuit n) (e : Layout (n+(k+m)) (k+m) a) : Prop :=
  ∀ g ∈ U, ∀ i : Fin g.active, ∃ j : Fin (k+m),
    e (.inl j) = Fin.castAdd (k+m) (g.wires (.inl i)) ∧
    j.val = position k (labels U) (g.wires (.inl i)).val

theorem directory (hk : k ≤ n) (hm : (labels U).length ≤ m) :
    ∃ a, ∃ e : Layout (n+(k+m)) (k+m) a,
      keeps (hk.trans (Nat.le_add_right n (k+m))) e ∧ Indexed k U e := by sorry

theorem placeAt {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    (g : Gate n) (hg : g ∈ U) :
    ∃ v : Gate (k+m), Redirect (position k (labels U)) g v ∧
      (placeGate (flat n (k+m)) g).act = (placeGate e v).act := by sorry

theorem realize {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    (P : Circuit n) (hp : P ⊆ U) :
    ∃ V : Circuit (k+m), List.Forall₂ (Redirect (position k (labels U))) P V ∧
      run (embed P k m) = run (place e V) := by sorry

theorem embed_norm (U : Circuit n) (h : k ≤ n) (m : ℕ) (x y : Space k) :
    ‖defect (embed U k m) (h.trans (Nat.le_add_right n (k+m))) x y‖ =
    ‖defect U h x y‖ := by sorry

theorem compact (hk : k ≤ n) (hm : (labels U).length ≤ m) :
    ∃ V : Circuit (k+m),
      List.Forall₂ (Redirect (position k (labels U))) U V ∧
      ∀ x y : Space k, ‖run V (clean k m x) - clean k m y‖ = ‖defect U hk x y‖ := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Records
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the distinct-address map to the two binary fields of each
gate. The matrix data and the print precision pass through unchanged.
Uses the same record format as MainSwapRecords. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation Control
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
variable {p : ℕ} {f : ℕ → ℕ}

theorem rank_fast : Fast (fun z : ℕ × Rows ℕ => rank z.2.vals z.1) := by sorry

def addresses (r : Rows Entry) : Rows ℕ :=
  ⟨(r.vals.map fun e => TMParse.wire e.g 0) ++ (r.vals.map fun e => TMParse.wire e.g 1)⟩

theorem addresses_fast : Fast addresses := by sorry

theorem addresses_eq (S : List (Slot n)) (p : ℕ) :
    (addresses (TMAdjoint.rows S p).2).vals.dedup = labels (S.map Slot.g) := by sorry

def send (r : ℕ × Rows ℕ) (i : ℕ) := position r.1 r.2.vals i

theorem send_fast : Fast (fun z : (ℕ × Rows ℕ) × ℕ => send z.1 z.2) := by sorry

theorem record_redirect (s : Slot n) (u : Gate m) (h : Redirect f s.g u) :
    Describes p u (reroute f (TMAdjoint.packet s p)) := by sorry

theorem records (S : List (Slot n)) (p : ℕ) {P : Circuit m}
    (h : List.Forall₂ (Redirect f) (S.map Slot.g) P) :
    List.Forall₂ (Describes p) P ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printer for exact reindexing of active wires using the distinct support of the
generated circuit. The defect on every pair of logical states is preserved.
Gate repetitions need no additional work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation Control PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)}

open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
variable {w u v : ℕ → ℕ} {C : ∀ x, Circuit (w x)} {D : ∀ x, Circuit (u x)}

def tape (k : ℕ) (r : Rows Entry) :=
  r.vals.flatMap (reroute (send (k,unique (addresses r))))

theorem tape_fast : Fast (fun z : ℕ × Rows Entry => tape z.1 z.2) := by sorry

theorem tape_sound (S : List (Slot n)) (p : ℕ) {U : Circuit m} (k : ℕ)
    (h : List.Forall₂ (Redirect (position k (labels (S.map Slot.g)))) (S.map Slot.g) U) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) U ts ∧
      unsigned m ++ tape k (TMAdjoint.rows S p).2 = unsigned m ++ ts.flatten := by sorry

theorem translated_uniform (hC : Generation.Uniform parameters w C)
    (hu : Fast u) (hv : Fast v)
    (h : ∀ x, List.Forall₂ (Redirect (position (v x) (labels (C x)))) (C x) (D x)) :
    Generation.Uniform parameters u D := by sorry

theorem compact_uniform (hC : Generation.Uniform parameters w C)
    (hv : Fast v) (hu : Fast u)
    (hw : ∀ x, v x ≤ w x) (hm : ∀ x, (labels (C x)).length ≤ u x) :
    let z := fun x => v x + u x
    ∃ D : ∀ x, Circuit (z x), Fast z ∧ Generation.Uniform parameters z D ∧
      Generation.Uniform parameters z (fun x => dagger (D x)) ∧
      ∀ x, (D x).length = (C x).length ∧
        ∀ y t : Space (v x), ‖defect (D x) (Nat.le_add_right _ _) y t‖ =
          ‖defect (C x) (hw x) y t‖ := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Translate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preserve all amplitudes, widths, and the exact gate count on diagonal
inputs. The same machine prints on arbitrary binary instance triples. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model EffectiveLibraryBits A2TM SmallUniform
open FourierSchur.Uniform (Instance params)
open SchurSlice (W)
open PulseCompact (defect)
open Recursion (weight)

theorem translate {p : ℝ} (hi : Issued p) :
    ∃ (P : Polynomial ℕ) (D : ∀ x : Instance, Circuit (W x.1+budget P x)) (J c : ℝ),
      0 < J ∧ 0 < c ∧ Generation.Uniform params _ D ∧
      ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
        let x : Instance := (i,i,q)
        (∀ y z, (GateBounds.narrow Main.data i i).valid y z → ‖y‖ = 1 →
          ‖run (D x) (clean (W i) (budget P x) y) - clean (W i) (budget P x) z‖ ≤ 1/(q:ℝ)) ∧
        budget P x ≤ i * P.eval (Nat.clog 2 (2*i*q)) ∧
        ((D x).length:ℝ) ≤ targetCost (weight p) J c x := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint resource bound for a reused, generated Fourier family. A single
public printer and its adjoint work at every diagonal input. Both have
the same polynomial in the reciprocal precision bit count. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model QueryPhysical EffectiveLibraryBits
open FourierSchur.Uniform (Instance params)
open SchurSlice (W)
open TransformReduction (Machine)
open InteractionLayerNext (Layer61)
open MainSwap.Direct (Source)
open MainInstall.Recursive (printFee include_width)
open SmallUniform (callParse)

theorem backwards {n : ℕ} (U : Circuit n) (x y : Space n) :
    ‖run (dagger U) y - x‖ = ‖run U x - y‖ := by sorry

theorem generated {T V : Machine} {lib : ℕ → Library} {K e t r : ℕ} {p v : ℝ}
    (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (src : Source V lib t K v r) (w : MainSpacePrint.Whole T K e p) (hp : 0 < p) :
    ∃ (B : Instance → ℕ) (U : ∀ x : Instance, Circuit (W x.1+B x)) (P Q : Polynomial ℕ),
      Fast (fun j => B (callParse j)) ∧ Generation.Uniform params _ U ∧
      Generation.Uniform params _ (fun x => dagger (U x)) ∧
      ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
        let x : Instance := (i,i,q)
        let R := Nat.clog 2 (2*i*q)
        B x ≤ i * P.eval R ∧
        ((B x + (U x).length:ℕ):ℝ) ≤ Recursion.weight p i i * ((Q.eval R:ℕ):ℝ) ∧
        (dagger (U x)).length = (U x).length ∧
        ∀ y z, (GateBounds.narrow Main.data i i).valid y z → ‖y‖ = 1 →
          ‖run (U x) (clean (W i) (B x) y) - clean (W i) (B x) z‖ ≤ 1/(q:ℝ) ∧
          ‖run (dagger (U x)) (clean (W i) (B x) z) - clean (W i) (B x) y‖ ≤ 1/(q:ℝ) := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Horner Compact Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Horner iteration with one clean workspace shared across all products -/
set_option autoImplicit false
set_option maxHeartbeats 65000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

def step (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) :
    MainXor.Map (size n p + size n w) (size n w) :=
  (MainXor.Map.lift (vector .plus hn hw)).comp ((MainXor.Map.lift (diagonal hn hw _ (coef κ d i))).pair
    ((mult F hn hw).comp (MainXor.Map.lift ((imaginary hn hp hw).comp (BinaryMap.fst (sz hn hp) _) |>.pair
      (BinaryMap.snd _ (sz hn hw))))))

theorem step_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) (hi : i < depth κ)
    (x : Block n p) :
    MainXor.Evaluates (step F hn hp hw κ d i) (join (block x) (block (pack w (partialValue κ d x i))))
      (block (pack w (partialValue κ d x (i+1)))) := by sorry

theorem step_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) (hi : Fast u) :
    MainXor.Printed (fun a => step F (hn a) (h₁ a) (h₂ a) (e a) (l a) (u a)) := by sorry

abbrev stateSpan (n p w : ℕ) := size n p + size n w

def pass (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) :
    MainXor.Map (stateSpan n p w) (stateSpan n p w) :=
  (MainXor.Map.lift (BinaryMap.fst (sz hn hp) (size n w))).pair (step F hn hp hw κ d i)

def seed (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    MainXor.Map (size n p) (stateSpan n p w) :=
  MainXor.Map.lift ((positiveId (sz hn hp)).pair (diagonal hn hw (size n p) 0))

def result (hn : 0<n) (p : ℕ) (hw : 0<w) :
    MainXor.Map (stateSpan n p w) (size n w) :=
  MainXor.Map.lift (BinaryMap.snd (size n p) (sz hn hw))

theorem pass_storage (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w)
    (κ d i : ℕ) : (pass F hn hp hw κ d i).scratch ≤ (pass F hn hp hw κ d 0).scratch := by sorry

def process (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) :
    MainXor.Map (size n p) (size n w) :=
  let T := pass F hn hp hw κ d
  (MainXor.Map.chain T (result hn p hw) (depth κ) (T 0).scratch
    (pass_storage F hn hp hw κ d) (Nat.zero_le _)).comp (seed hn hp hw)

theorem process_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) (x : Block n p) :
    MainXor.Evaluates (process F hn hp hw κ d) (block x) (block (prepare κ d w x)) := by sorry

theorem pass_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) (hi : Fast u) :
    MainXor.Printed (fun a => pass F (hn a) (h₁ a) (h₂ a) (e a) (l a) (u a)) := by sorry

theorem process_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) :
    MainXor.Printed (fun a => process F (hn a) (h₁ a) (h₂ a) (e a) (l a)) := by sorry

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Composite relative rotations on the two planes -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

def shift (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    MainXor.Map (size n w + size n q) (size n q) :=
  let A := trim hn hw hq hb
  (MainXor.Map.lift (duo (sp hn hw) (sp hn hw) A A)).comp ((mult F hn hw).comp
    (MainXor.Map.lift (duo (sz hn hw) (sz hn hq) (turnMap hn hw t) (center hn hq hw))))

theorem shift_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (a : Block n w) (x : Block n q) :
    MainXor.Evaluates (shift F hn hw hq hb t) (join (block a) (block x)) (block (shiftWords w b t a x)) := by sorry

theorem shift_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    MainXor.Printed (fun a => shift F (hn a) (hw a) (hq a) (hb a) t) := by sorry

def pushMap (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    MainXor.Map (regWidth n w q) (regWidth n w q) :=
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hw) (planeWidth n q)))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n w) (pl hn hq)))
  let I := (MainXor.Map.lift (BinaryMap.fst (sz hn hq) (size n q))).comp Z
  let J := (MainXor.Map.lift (BinaryMap.snd (size n q) (sz hn hq))).comp Z
  let D := (MainXor.Map.lift (vector .diff hn hq)).comp (J.pair ((shift F hn hw hq hb t).comp (C.pair I)))
  C.pair (D.pair I)

theorem pushMap_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (x : Reg n w q) :
    MainXor.Evaluates (pushMap F hn hw hq hb t) (reg x) (reg (push w b t x)) := by sorry

def pullMap (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    MainXor.Map (regWidth n w q) (regWidth n w q) :=
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hw) (planeWidth n q)))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n w) (pl hn hq)))
  let I := (MainXor.Map.lift (BinaryMap.fst (sz hn hq) (size n q))).comp Z
  let J := (MainXor.Map.lift (BinaryMap.snd (size n q) (sz hn hq))).comp Z
  let D := (MainXor.Map.lift (vector .plus hn hq)).comp (I.pair ((shift F hn hw hq hb t).comp (C.pair J)))
  C.pair (J.pair D)

theorem pullMap_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (x : Reg n w q) :
    MainXor.Evaluates (pullMap F hn hw hq hb t) (reg x) (reg (pull w b t x)) := by sorry

theorem pushMap_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    MainXor.Printed (fun a => pushMap F (hn a) (hw a) (hq a) (hb a) t) := by sorry

def pushTriple (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pushMap F hn hw hq hb false
  let B := pushMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pushTriple_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    MainXor.Evaluates (pushTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q) x)) := by sorry

theorem pullMap_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    MainXor.Printed (fun a => pullMap F (hn a) (hw a) (hq a) (hb a) t) := by sorry

def pullTriple (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pullMap F hn hw hq hb false
  let B := pullMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pullTriple_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    MainXor.Evaluates (pullTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q).symm x)) := by sorry

end FourierSchur.MainHorner.Compact

end
end
