import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.Interactions.WindowMarks
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.PulseCircuits.VisitPayment
import FourierSchur.PulseCircuits.RegisterLoadingCut
import FourierSchur.RowOperations.RowRecursionPrintJoin
import FourierSchur.RowOperations.RowExtensionStop
import FourierSchur.AlphabetCircuits.RankScan
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.Uniformity.Program
import FourierSchur.RowOperations.RowExtensionPrinterChain
set_option Elab.async true

-- Main Swap Path
section

/-! Keep literal gate intervals when opening basis-call and swap labels.
A route supplies each embedding, conjugation and adjoint in order. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
variable {k n m s b g : ℕ} {U : Circuit n} {lib : Library} {l : List ℕ}

inductive Route (k : ℕ) : ℕ → Type
  | start : Route k k
  | inverse {n : ℕ} (r : Route k n) : Route k n
  | conj {n : ℕ} (r : Route k n) : Route k n
  | push {n m a : ℕ} (r : Route k m) (e : Layout n m a) : Route k n

namespace Route

noncomputable def apply : {n : ℕ} → Route k n → Circuit k → Circuit n
  | _, .start, c => c
  | _, .inverse r, c => dagger (r.apply c)
  | _, .conj r, c => (r.apply c).map QuerySegmentsConjugate.gate
  | _, .push r e, c => Control.place e (r.apply c)

noncomputable def reverse : {n : ℕ} → Route k n → Bool
  | _, .start => false
  | _, .inverse r => !r.reverse
  | _, .conj r => r.reverse
  | _, .push r _ => r.reverse

noncomputable def compose (r : Route k m) : {n : ℕ} → Route m n → Route k n
  | _, .start => r
  | _, .inverse p => .inverse (r.compose p)
  | _, .conj p => .conj (r.compose p)
  | _, .push p e => .push (r.compose p) e

theorem apply_compose (r : Route k m) (p : Route m n) (c : Circuit k) :
    (r.compose p).apply c = p.apply (r.apply c) := by
  induction p <;> simp [compose,apply, *]

theorem length (r : Route k n) (c : Circuit k) : (r.apply c).length = c.length := by
  induction r <;> simp [apply,dagger_cost,Control.place_length, *]

theorem append (r : Route k n) (c d : Circuit k) :
    r.apply (c++d) = if r.reverse then r.apply d ++ r.apply c else r.apply c ++ r.apply d := by
  induction r with
  | start => rfl
  | inverse r ih =>
    cases h : r.reverse <;> simp [apply,reverse,h,ih,dagger]
  | «conj» r ih =>
    cases h : r.reverse <;> simp [apply,reverse,h,ih]
  | push r e ih =>
    cases h : r.reverse <;> simp [apply,reverse,h,ih,Control.place]

theorem inside (r : Route k n) {c d : Circuit k}
    (h : ∃ x y : Circuit k, c = x ++ d ++ y) :
    ∃ x y : Circuit n, r.apply c = x ++ r.apply d ++ y := by
  obtain ⟨x,y,rfl⟩ := h
  rw [append,append]
  cases h : r.reverse
  · exact ⟨r.apply x,r.apply y,rfl⟩
  exact ⟨r.apply y,r.apply x,(List.append_assoc ..).symm⟩

theorem billed (r : Route k n) {c : Circuit k} (hc : lib k b c) :
    Extended lib n b (r.apply c) := by
  induction r with
  | start => exact .seed hc
  | inverse r ih => exact .inverse ih
  | «conj» r ih => exact .conjugate ih
  | push r e ih => exact .layout e ih

end Route

theorem locate (h : Extended lib n b U) :
    ∃ k : ℕ, ∃ c : Circuit k, ∃ r : Route k n, lib k b c ∧ U = r.apply c := by
  induction h with
  | seed hc => exact ⟨_,_,.start,hc,rfl⟩
  | inverse _ ih =>
    obtain ⟨k,c,r,hc,rfl⟩ := ih
    exact ⟨k,c,.inverse r,hc,rfl⟩
  | conjugate _ ih =>
    obtain ⟨k,c,r,hc,rfl⟩ := ih
    exact ⟨k,c,.conj r,hc,rfl⟩
  | layout e _ ih =>
    obtain ⟨k,c,r,hc,rfl⟩ := ih
    exact ⟨k,c,.push r e,hc,rfl⟩

inductive Piece (n : ℕ)
  | plain (c : Circuit n)
  | copy (b : ℕ) {k : ℕ} (c : Circuit k) (r : Route k n)

namespace Piece
def gates : Piece n → Circuit n
  | .plain c => c
  | .copy _ c r => r.apply c

def valid (lib : Library) : Piece n → Prop
  | .plain _ => True
  | .copy b c _ => lib _ b c

def cost : Piece n → ℕ
  | .plain c => c.length
  | .copy _ _ _ => 0

def key : Piece n → List ℕ
  | .plain _ => []
  | .copy b _ _ => [b]

theorem billing {v : Piece n} (h : v.valid lib) :
    Billed (Extended lib) v.gates v.cost v.key := by
  cases v with
  | plain c => exact .gates _
  | copy b c r => exact .call (r.billed h)

end Piece

def Outline (lib : Library) (U : Circuit n) (g : ℕ) (l : List ℕ) (s : List (Piece n)) :=
  U = s.flatMap Piece.gates ∧ g = (s.map Piece.cost).sum ∧
  l = s.flatMap Piece.key ∧ ∀ v ∈ s, v.valid lib

theorem trace (h : Billed (Extended lib) U g l) : ∃ s, Outline lib U g l s := by
  induction h with
  | gates c => exact ⟨[.plain c],by simp [Outline,Piece.valid,Piece.cost,Piece.gates,Piece.key]⟩
  | @call b _ h =>
    obtain ⟨k,c,r,hc,rfl⟩ := locate h
    exact ⟨[.copy b c r],by simp [Outline,Piece.valid,Piece.cost,Piece.gates,Piece.key,hc]⟩
  | seq _ _ ih ij =>
    obtain ⟨s,h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨t,g₁,g₂,g₃,g₄⟩ := ij
    refine ⟨s++t,?_,?_,?_,?_⟩
    · rw [List.flatMap_append,← h₁,← g₁]
    · rw [List.map_append,List.sum_append,← h₂,← g₂]
    · rw [List.flatMap_append,← h₃,← g₃]
    · intro v hv
      exact (List.mem_append.mp hv).elim (h₄ v) (g₄ v)

theorem Outline.bill {s : List (Piece n)} (h : Outline lib U g l s) :
    Billed (Extended lib) U g l := by
  obtain ⟨rfl,rfl,rfl,h⟩ := h
  induction s with
  | nil => exact .gates []
  | cons v s ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.flatMap_cons]
    exact (Piece.billing (h _ List.mem_cons_self)).seq
      (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)))

theorem Outline.interval {s : List (Piece n)} (h : Outline lib U g l s) (hb : b ∈ l) :
    ∃ k : ℕ, ∃ c : Circuit k, ∃ r : Route k n, lib k b c ∧
      ∃ x y : Circuit n, U = x ++ r.apply c ++ y := by
  obtain ⟨rfl,rfl,rfl,h⟩ := h
  obtain ⟨v,hv,hj⟩ := List.mem_flatMap.mp hb
  have hc := h v hv
  obtain ⟨x,y,rfl⟩ := List.append_of_mem hv
  cases v with
  | plain => simp [Piece.key] at hj
  | copy a c r =>
    have hba : b = a := List.mem_singleton.mp hj
    subst a
    exact ⟨_,c,r,hc,x.flatMap Piece.gates,y.flatMap Piece.gates,by
      rw [List.flatMap_append,List.flatMap_cons,List.append_assoc];rfl⟩

theorem physical (h : Billed (Extended lib) U g l) (hb : b ∈ l) :
    ∃ k : ℕ, ∃ c : Circuit k, ∃ r : Route k n, lib k b c ∧
      ∃ x y : Circuit n, U = x ++ r.apply c ++ y := by
  obtain ⟨s,h⟩ := trace h
  exact h.interval hb

end FourierSchur.MainSwap.Direct

end
end

-- Main Swap Route
section

/-! Normalize an arbitrarily nested route to one pair of orientation
bits and one map on the active wires. Inactive wires retain their
literal order inside each Lean gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap.Direct.Route
open Model QuerySegmentsConjugate
variable {k n a : ℕ}

noncomputable def index : {n : ℕ} → Route k n → Fin k → Fin n
  | _, .start, i => i
  | _, .inverse r, i => r.index i
  | _, .conj r, i => r.index i
  | _, .push r e, i => e (.inl (r.index i))

noncomputable def idle : {n : ℕ} → Route k n → ℕ → ℕ
  | _, .start, b => b
  | _, .inverse r, b => r.idle b
  | _, .conj r, b => r.idle b
  | _, @Route.push _ _ _ t r _, b => r.idle b + t

noncomputable def weave (b : ℕ) (L : Layout k a b) :
    {n : ℕ} → (r : Route k n) → Layout n a (r.idle b)
  | _, .start => L
  | _, .inverse r => weave b L r
  | _, .conj r => weave b L r
  | _, .push r e => Control.nest e (weave b L r)

theorem active {b : ℕ} (r : Route k n) (L : Layout k a b) (j : Fin a) :
    r.weave b L (.inl j) = r.index (L (.inl j)) := by
  induction r with
  | start => rfl
  | inverse r ih => exact ih
  | «conj» r ih => exact ih
  | push r e ih => exact congrArg (fun x => e (.inl x)) ih

def expand (r : Route k n) (g : Gate k) : Gate n :=
  ⟨g.active,g.arity,r.idle g.inactive,r.weave g.inactive g.wires,g.U⟩

noncomputable def mirroredBit : {n : ℕ} → Route k n → Bool
  | _, .start => false
  | _, .inverse r => r.mirroredBit
  | _, .conj r => !r.mirroredBit
  | _, .push r _ => r.mirroredBit

def variant (c : Circuit k) (star rev : Bool) : Circuit k :=
  let f := if star then c.map gate else c
  if rev then dagger f else f

theorem reflection (U : UnitaryOn k) : mirrored (mirrored U) = U := by
  apply LinearIsometryEquiv.ext
  intro x
  change bar (bar (U (bar (bar x)))) = U x
  rw [bar_twice,bar_twice]

theorem gate_twice (g : Gate k) : gate (gate g) = g := by
  simp only [gate,reflection]

theorem gate_dagger (g : Gate k) : gate (Gate.dagger g) = Gate.dagger (gate g) := rfl

theorem inverse_variant (c : Circuit k) (u v : Bool) :
    dagger (variant c u v) = variant c u (!v) := by
  cases v
  · rfl
  change dagger (dagger (if u then c.map gate else c)) = _
  have he : Gate.dagger ∘ Gate.dagger = (id : Gate k → Gate k) := by funext g; rfl
  rw [dagger,dagger,← List.map_reverse,List.reverse_reverse,List.map_map,he,List.map_id]
  rfl

theorem variant_conj (c : Circuit k) (u v : Bool) :
    (variant c u v).map gate = variant c (!u) v := by
  have he : gate ∘ gate = (id : Gate k → Gate k) := by funext g; exact gate_twice g
  have hc : ∀ d : Circuit k, (dagger d).map gate = dagger (d.map gate) := by
    intro d
    rw [dagger,dagger,← List.map_reverse,List.map_map,List.map_map]
    exact congrArg (fun f => d.reverse.map f) (funext gate_dagger)
  have ht : (c.map gate).map gate = c := by rw [List.map_map,he,List.map_id]
  cases u <;> cases v <;> simp only [variant,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_false,if_true,hc,ht]

theorem expand_dagger (r : Route k n) (c : Circuit k) :
    dagger (c.map r.expand) = (dagger c).map r.expand := by
  rw [dagger,dagger,← List.map_reverse,List.map_map,List.map_map]
  rfl

theorem expand_conj (r : Route k n) (c : Circuit k) :
    (c.map r.expand).map gate = (c.map gate).map r.expand := by
  rw [List.map_map,List.map_map]
  rfl

theorem normalized (r : Route k n) (c : Circuit k) :
    r.apply c = (variant c r.mirroredBit r.reverse).map r.expand := by
  induction r with
  | start =>
    have he : (Route.start (k:=k)).expand = id := by funext g; rfl
    rw [he,List.map_id]
    rfl
  | inverse r ih =>
    rw [apply,ih,expand_dagger,inverse_variant]
    rfl
  | «conj» r ih =>
    rw [apply,ih,expand_conj,variant_conj]
    rfl
  | push r e ih =>
    rw [apply,ih,Control.place,List.map_map]
    rfl

end FourierSchur.MainSwap.Direct.Route

end
end

-- Main Physical Child
section

/-! A concrete supplier of the residual encoder of Algorithm 5.2.
Convert both capacities through the exact same row streams.
The additional rectangular Fourier call belongs to the child. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainPhysical
open Model NandCompiler RectShift CutWidthProjection
open RowRecursionPath (pack fee Item)
open RowRecursionBoundary (fit path decode_one price)
open RowRecursionChild (cap Encoder)
open AppendPort (label)
open RowRecursionPrice (tolerance)
open GateBounds (narrow)
variable {M d v N L : ℕ}

def transferFee (N d v : ℕ) : ℝ :=
  (fee (d*v) N d : ℝ) + (fee (d*v) (d*v) d : ℝ)

theorem resize_paths (hd : 2 ≤ d) (hv : 1 ≤ v) (hn : N ≤ d*v) :
    Move (fun q : Inputs N d v => ket (RectEncoder.input (label q)))
      (fun q => ket (path q)) (transferFee N d v) 0 := by
  have hbound : d ≤ 2*(d*v) :=
    (Nat.le_mul_of_pos_right d hv).trans (Nat.le_mul_of_pos_left _ (by decide))
  let source : Inputs N d v → Item (d*v) N d v :=
    fun q => ⟨fit q,Nat.le_of_lt_succ q.1.isLt⟩
  let dest : Inputs N d v → Item (d*v) (d*v) d v :=
    fun q => ⟨fit q,Nat.le_of_lt_succ (fit q).1.isLt⟩
  have hf := exact_move ((pack v hd hbound hn).reindex source)
  have hg := exact_move ((pack v hd hbound le_rfl).reindex dest)
  have hx := hf.trans hg.symm
  rw [zero_add] at hx
  exact hx

def childFee (M d v L : ℕ) (g C : ℝ) (c : ℕ) :=
  transferFee (cap M d v) d v +
    ((price (cap M d v) (d*v) d:ℝ) + (3*g+C*(d*v:ℕ)*(L:ℝ)^c))

theorem child_device (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {M d v L : ℕ} {g : ℝ}, 2 ≤ d → 1 ≤ v →
      1 ≤ (L:ℝ) → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      (narrow Main.data (d*v) v).has g (tolerance A L/80) →
      ∀ hp : 1 ≤ d, Encoder M d v hp (childFee M d v L g C c) (tolerance A L) := by
  obtain ⟨C,c,h⟩ := decode_one (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro M d v L g hd hv hl he hf hp
  have hc := h (M:=cap M d v) hp hv le_rfl hl he hf
  have ht := resize_paths hd hv (min_le_right M (d*v))
  have hx := ht.trans hc.symm
  rw [zero_add,AppendPort.column_one] at hx
  exact RecursionNodeResize.to_encoder rfl hx

end FourierSchur.MainPhysical

end
end

-- Main Swap Route Print
section

/-! Print exact, nested layouts with one wire-address pass. Only the
two orientation bits and the final active addresses must be computed.
No description of an exponentially large permutation is requested. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.MainSwap.Direct.Route
open Model Model.Generation
open Computability EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallUniform (binary_k reroute reroute_fast)
open TMPlaceCore (fast_unsigned)
open TMAdjointGate (Entry)
open TMList (Rows)
open SKInput (Slot)
open SmallEraseTM (parameters)
open InteractionLayerNext (Printed)
variable {n N : ℕ}

theorem index_wire (L : Route n N) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L.index i).val = f i.val)
    (g : Gate n) (a : ℕ) (ha : a < g.active) :
    TMParse.wire (expand L g) a = f (TMParse.wire g a) := by
  let i : Fin g.active := ⟨a,ha⟩
  change TMParse.wire (expand L g) i.val = f (TMParse.wire g i.val)
  rw [TMParse.wire_valid g i,TMParse.wire_valid (expand L g) i]
  change (L.weave g.inactive g.wires (.inl i)).val = _
  rw [active]
  exact hf (g.wires (.inl i))

theorem record_on (L : Route n N) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L.index i).val = f i.val)
    (s : Slot n) (p : ℕ) :
    Describes p (expand L s.g) (reroute f (TMAdjoint.packet s p)) := by
  refine ⟨s.read p,s.acc p,?_⟩
  rw [TMMatrix.record_eq (expand L s.g) (s.read p)]
  change (if decide (s.g.active = 2) then [Γ'.bra] ++ unsigned 2 ++
      (unsigned (f (TMParse.wire s.g 0)) ++ unsigned (f (TMParse.wire s.g 1)))
    else [Γ'.bra] ++ unsigned 1 ++ unsigned (f (TMParse.wire s.g 0))) ++
      code (s.read p) ++ [Γ'.ket] = _
  rcases s.g.arity with h|h
  · rw [if_neg (by simp [h]),(TMParse.one_heading (expand L s.g) h).1,
      index_wire L f hf s.g 0 (by omega)]
    rfl
  · rw [if_pos (by simp [h]),TMParse.two_heading (expand L s.g) h,
      index_wire L f hf s.g 0 (by omega),index_wire L f hf s.g 1 (by omega)]
    rfl

theorem list_on (L : Route n N) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L.index i).val = f i.val)
    (S : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) ((S.map Slot.g).map (expand L))
      ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by
  induction S with
  | nil => exact .nil
  | cons s S ih => exact .cons (record_on L f hf s p) ih

variable {ι α : Type} {params : Encoding ι Bool}
  {w u : ι → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_expand [Data α] (hC : Generation.Uniform params w C) (L : ∀ i, Route (w i) (u i))
    (param : ι → α) (f : α → ℕ → ℕ) (hf : Fast (fun z : α × ℕ => f z.1 z.2))
    (he : ∀ i j, ((L i).index j).val = f (param i) j.val)
    (hu : Writes (charge params C) (query params) (fun q => unsigned (u q.1)))
    (hp : Writes (charge params C) (query params) (fun q => code (param q.1))) :
    Generation.Uniform params u (fun i => (C i).map (expand (L i))) := by
  obtain ⟨S,hS,h⟩ := SKInput.input C hC
  have hi := TMParse.split_writes (N:=fun q : ι × ℕ => w q.1)
    (fun q => S q.1) Prod.snd h
  have ht : Writes (charge params C) (query params)
      (fun q => code (TMAdjoint.rows (S q.1) q.2)) :=
    TMList.writes_congr hi (fun _ => TMAdjoint.code_rows _ _)
  have hb := (fast_id (α:=ℕ × Rows Entry)).snd.apply
    (u:=fun q : ι × ℕ => TMAdjoint.rows (S q.1) q.2) ht
  let tag := fun q : ι × ℕ => (param q.1,(TMAdjoint.rows (S q.1) q.2).2)
  have hx : Writes (charge params C) (query params) (fun q => code (tag q)) :=
    EffectiveLibraryInteger.tuple (f:=fun q : ι × ℕ => param q.1)
      (g:=fun q => (TMAdjoint.rows (S q.1) q.2).2) hp hb
  have hz := (TMList.fast_emit (reroute_fast (f:=f) hf)).apply (u:=tag) hx
  have eq : charge params (width:=u) (fun i => (C i).map (expand (L i))) = charge params C := by
    funext i
    simp only [charge,List.length_map]
  apply (uniform_iff _ _).mpr
  refine ⟨fun q => unsigned (u q.1) ++ (tag q).2.vals.flatMap (reroute (f (tag q).1)),?_,?_⟩
  · rw [eq]
    exact hu.append hz
  · intro q
    refine ⟨(tag q).2.vals.map (reroute (f (tag q).1)),?_,?_⟩
    · dsimp only
      rw [← hS q.1]
      exact list_on _ _ (he q.1) _ _
    · simp only [List.flatMap_def]

theorem variant_printed {U : ℕ → Σ n, Circuit n} {c b : ℕ → Bool}
    (hu : Printed U) (hc : Fast c) (hb : Fast b) :
    Printed (fun i => ⟨(U i).1,variant (U i).2 (c i) (b i)⟩) := by
  have h : (fun i => (⟨(U i).1,variant (U i).2 (c i) (b i)⟩ : Σ n, Circuit n)) =
      (fun i => InteractionLayerNext.Slot.selectCall (U i) (c i) (b i)) := by
    funext i
    cases c i <;> cases b i <;> rfl
  rw [h]
  exact InteractionLayerNext.Slot.selectCall_printed hu hc hb

theorem print {U : ℕ → Σ n, Circuit n} {m : ℕ → ℕ}
    (hu : Printed U) (hm : Fast m)
    (r : ∀ i, Route (U i).1 (m i)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun z : ℕ × ℕ => f z.1 z.2))
    (he : ∀ i j, ((r i).index j).val = f i j.val)
    (hc : Fast (fun z => (r z).mirroredBit))
    (hb : Fast (fun z => (r z).reverse)) :
    Printed (fun i => ⟨m i,(r i).apply (U i).2⟩) := by
  let C := fun i => variant (U i).2 (r i).mirroredBit (r i).reverse
  have hz : Generation.Uniform parameters (fun i => (U i).1) C := (variant_printed hu hc hb).2.1
  have hu' := (fast_unsigned.comp hm).apply (u:=Prod.fst) (binary_k C)
  have hh := uniform_expand hz r id f hf he hu' (binary_k C)
  have hw : Generation.Uniform parameters m (fun i => (r i).apply (U i).2) := by
    simp only [normalized]
    exact hh
  exact ⟨hm,hw,TMAdjoint.uniform_dagger hw⟩

end FourierSchur.MainSwap.Direct.Route

end
end

-- Recursive Compiler Motion
section

/-! Composition allowing the middle, width-projected vector to be a
strict contraction. Bounds are on the entire padded state. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RecursiveCompiler
open Model SmallUniform InteractionLayerNext EffectiveLibraryBits
open scoped Classical
variable {n m k N P : ℕ} {x : Space n} {y : Space m} {z : Space k} {ε δ : ℝ}
    {c d : Σ n, Circuit n}

def Maps (c : Σ n, Circuit n) (x : Space n) (y : Space m) (ε : ℝ) : Prop :=
  ∃ h : n ≤ c.1, ∃ h' : m ≤ c.1, ‖run c.2 (ReachPad h x) - ReachPad h' y‖ ≤ ε

theorem Maps.reverse (h : Maps c x y ε) : Maps (Rows.directed c true) y x ε := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨b,a,?_⟩
  change ‖run (dagger c.2) (ReachPad b y)-ReachPad a x‖ ≤ ε
  rw [run_dagger,← (run c.2).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact e

theorem Maps.seq (h : Maps c x y ε) (h' : Maps d y z δ) :
    Maps (chain c d) x z (ε+δ) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨s,t,f⟩ := h'
  have i := le_max_left c.1 d.1
  have j := le_max_right c.1 d.1
  refine ⟨a.trans i,t.trans j,?_⟩
  change ‖run (widen i c.2 ++ widen j d.2) (ReachPad (a.trans i) x) -
    ReachPad (t.trans j) z‖ ≤ ε+δ
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (run (widen j d.2) (ReachPad (b.trans i) y)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub,LinearIsometryEquiv.norm_map,← ReachPad_comp a i,← ReachPad_comp b i,
      widen_run,← map_sub,LinearIsometry.norm_map]
    exact e
  · rw [← ReachPad_comp s j,← ReachPad_comp t j,widen_run,← map_sub,LinearIsometry.norm_map]
    exact f

theorem Maps.weaken (h : Maps c x y ε) (hle : ε ≤ δ) : Maps c x y δ := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,e.trans hle⟩

def leave (p : ℕ) (c : Σ n, Circuit n) : Σ n, Circuit n :=
  ⟨p+c.1,SchurControl.carry p c.2⟩

theorem leave_length (p : ℕ) (c : Σ n, Circuit n) :
    (leave p c).2.length = c.2.length :=
  Control.place_length _ _

theorem leave_printed {U : ℕ → Σ n, Circuit n} {p : ℕ → ℕ} (hp : Fast p) (hc : Printed U) :
    Printed (fun q => leave (p q) (U q)) := by
  have h := carry_uniform hc.2.1 hp
  exact ⟨nplus hp hc.1,h,TMAdjoint.uniform_dagger h⟩

theorem leave_action {X I : Type} [Fintype I] {f : X → Space n} {g : X → Space m}
    (h : PortAction c.2 f g ε) (he : 0 ≤ ε)
    (a : I → ℂ) (q : I → X) (k : I → Bits P) :
    let u := ∑ i, a i • RectShift.front (k i) (f (q i))
    let v := ∑ i, a i • RectShift.front (k i) (g (q i))
    Maps (leave P c) u v (ε*‖u‖) := by
  obtain ⟨s,t,e⟩ := (h.reindex q).carry he k
  exact ⟨s,t,(e I id a).2⟩

end FourierSchur.RecursiveCompiler

namespace FourierSchur.RecursiveCompiler.Erase
open Model NandCompiler SmallUniform EffectiveLibraryBits
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open InteractionLayerNext (Printed)
variable {p n : ℕ}

def taps (p n : ℕ) : ℕ → ℕ :=
  joinAt (n+p) (joinAt n (fun i => p+i) id) (fun i => p+n+i)

theorem safe (p n : ℕ) : Accepts (p+n+1+2) (n+p+1) (taps p n) :=
  join_safe (join_safe ((seq_at p n).weaken (by omega))
    ((seq_safe p).weaken (by omega))) ((seq_at (p+n) 1).weaken (by omega))
def rule (p n : ℕ) := tapRule (safe p n)
theorem read (z : Bits p) (x : Bits n) (a : Bits 1) :
    (rule p n).Maps (join (join z x) a) (join (join x z) a) := by
  intro v h _
  obtain ⟨h,ha⟩ := at_join.mp h
  obtain ⟨hz,hx⟩ := at_join.mp h
  rw [Nat.zero_add] at hx ha
  exact ((reads_at hx).joined (reads_seq hz)).joined (reads_at ha)

def room (p n : ℕ) := p+n+1+(n+p+1)+3
theorem capacity (p n : ℕ) : p+n+1+(n+p+1)+2 < room p n := Nat.lt_succ_self _
abbrev gate (p n : ℕ) : Σ k, Circuit k := ⟨room p n,
  wireBridge (rule p n) (rule n p) (Nat.succ_pos _) (Nat.succ_pos _) (capacity p n)⟩

theorem fee (p n : ℕ) : (gate p n).2.length+6*(gate p n).1 ≤ 81+15*(p+n) := by
  have h := (wireBridge_fee (rule p n) (rule n p)
    (Nat.succ_pos _) (Nat.succ_pos _) (capacity p n)).2
  refine (Nat.add_le_add_right h (6*room p n)).trans ?_
  unfold room
  omega

theorem swap (z : Bits p) (x : Bits n) (hi : p+n ≤ room p n) (ho : n+p ≤ room p n) :
    run (gate p n).2 (ReachPad hi (ket (join z x))) = ReachPad ho (ket (join x z)) := by
  have hi' : p+n+1 ≤ room p n := by unfold room; omega
  have ho' : n+p+1 ≤ room p n := by unfold room; omega
  rw [← ReachPad_comp (Nat.le_add_right _ 1) hi',← ReachPad_comp (Nat.le_add_right _ 1) ho',
    ReachPad_add,ReachPad_add,clean_ket,clean_ket]
  exact wireBridge_run _ _ _ hi' ho' (read z x (zeros 1)) (read x z (zeros 1))

theorem remove (p : ℕ) (x : Space n) :
    Maps (gate p n) (front (zeros p) x) x 0 := by
  have hi : p+n ≤ room p n := by unfold room; omega
  have ho : n+p ≤ room p n := by unfold room; omega
  refine ⟨hi,(Nat.le_add_right _ _).trans ho,?_⟩
  change ‖run (gate p n).2 (ReachPad hi (front (zeros p) x)) -
    ReachPad ((Nat.le_add_right _ _).trans ho) x‖ ≤ 0
  have e : run (gate p n).2 (ReachPad hi (front (zeros p) x)) =
      ReachPad ((Nat.le_add_right _ _).trans ho) x := by
    rw [← ReachPad_comp (Nat.le_add_right n p) ho,← NandCompiler.expand x]
    simp only [front_sum,front_smul,front_ket,map_sum,map_smul,ReachPad_add,clean_ket,swap _ _ hi ho]
  rw [e,sub_self,norm_zero]

section
variable {P N : ℕ → ℕ}
theorem taps_fast (p : Fast P) (n : Fast N) : TableBits (fun q => taps (P q) (N q)) :=
  joinAt_fast (nplus n p)
    (joinAt_fast n (A:=fun q i => P q+i) (B:=fun _ => id)
      (fun {_} hi => nplus p hi) (fun {_} hi => hi))
    (B:=fun q i => P q+N q+i) (fun {_} hi => nplus (nplus p n) hi)

theorem binary (p : Fast P) (n : Fast N) : Printed (fun q => gate (P q) (N q)) := by
  have hi := nplus (nplus p n) (fast_const 1)
  have ho := nplus (nplus n p) (fast_const 1)
  have h := nplus (nplus hi ho) (fast_const 3)
  have hp := p.comp TMPair.unpair.fst
  have hn := n.comp TMPair.unpair.fst
  have pr := wireBridge_print (r:=fun q => rule (P q) (N q)) (s:=fun q => rule (N q) (P q))
    hi ho (fast_const 2) h
    (tapRule_print (fun q => safe (P q) (N q)) (taps_fast hp hn))
    (tapRule_print (fun q => safe (N q) (P q)) (taps_fast hn hp))
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) (fun _ => capacity _ _)
  exact ⟨h,pr,TMAdjoint.uniform_dagger pr⟩
end
end FourierSchur.RecursiveCompiler.Erase

end
end

-- Recursive Compiler Head
section

/-! An exact transformation of the header in front of an arbitrary
entangled payload. Two explicit generated swaps free its work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model InteractionLayerNext SmallUniform EffectiveLibraryBits
open NandCompiler (ket join)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
variable {p n m : ℕ} {q : Σ j, Circuit j} {x y : Bits p} {a b : Space n}

theorem Maps.exact_run (h : Maps q a b 0) (i : n ≤ q.1) :
    run q.2 (ReachPad i a) = ReachPad i b := by
  obtain ⟨_,_,e⟩ := h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)

theorem stick (x : Bits p) (n : ℕ) :
    PortAction (Erase.gate p n).2 (fun z : Bits n => front x (ket z))
      (fun z => front z (ket x)) 0 := by
  have i : p+n ≤ Erase.room p n := by unfold Erase.room; omega
  have j : n+p ≤ Erase.room p n := by unfold Erase.room; omega
  refine PortAction.of_exact i j fun z => ?_
  rw [front_ket,front_ket]
  exact Erase.swap x z i j

def onHead (p n : ℕ) (c : Σ j, Circuit j) :=
  chain (Erase.gate p n) (chain (leave n c) (Erase.gate n p))

theorem onHead_fits (p n : ℕ) (q : Σ j, Circuit j) : p+n ≤ (onHead p n q).1 :=
  le_trans (show p+n ≤ Erase.room p n by unfold Erase.room; omega) (le_max_left _ _)

theorem onHead_run (hq : p ≤ q.1) (e : run q.2 (ReachPad hq (ket x)) = ReachPad hq (ket y))
    (v : Space n) :
    run (onHead p n q).2 (ReachPad (onHead_fits p n q) (front x v)) =
      ReachPad (onHead_fits p n q) (front y v) := by
  have h : PortAction q.2 (fun _ : Bits n => ket x) (fun _ => ket y) 0 :=
    PortAction.of_exact hq hq (fun _ => e)
  have k : PortAction (Erase.gate n p).2 (fun z : Bits n => front z (ket y))
      (fun z => front y (ket z)) 0 := by
    have i : n+p ≤ Erase.room n p := by unfold Erase.room; omega
    have j : p+n ≤ Erase.room n p := by unfold Erase.room; omega
    refine PortAction.of_exact i j fun z => ?_
    rw [front_ket,front_ket]
    exact Erase.swap z y i j
  have g := chain_action (c:=Erase.gate p n) (c':=chain (leave n q) (Erase.gate n p))
    (stick x n) (chain_action (c:=leave n q) (c':=Erase.gate n p)
      (h.carry le_rfl id) k)
  obtain ⟨i,j,hh⟩ := g
  have t := (hh (Bits n) id (fun z => v z)).2
  simp only [zero_add,zero_mul,id_eq] at t
  apply Maps.exact_run _ (onHead_fits p n q)
  refine ⟨i,j,?_⟩
  have hx : front x v = ∑ z, v z • front x (ket z) := by
    conv_lhs => rw [← NandCompiler.expand v]
    rw [front_sum]
    simp only [front_smul]
  have hy : front y v = ∑ z, v z • front y (ket z) := by
    conv_lhs => rw [← NandCompiler.expand v]
    rw [front_sum]
    simp only [front_smul]
  rw [hx,hy]
  exact t

theorem onHead_fee (p n : ℕ) (q : Σ j, Circuit j) :
    (onHead p n q).2.length+6*(onHead p n q).1 ≤
      q.2.length+6*q.1 + 2*(81+15*(p+n)) + 6*n := by
  have h := Erase.fee p n
  have k := Erase.fee n p
  have e : (leave n q).1 = n+q.1 := rfl
  rw [onHead,chain_length,chain_length,leave_length,chain_width,chain_width,e]
  omega

theorem onHead_printed {P N : ℕ → ℕ} {U : ℕ → Σ j, Circuit j}
    (hp : Fast P) (hn : Fast N) (hu : Printed U) :
    Printed (fun q => onHead (P q) (N q) (U q)) :=
  chain_printed (Erase.binary hp hn)
    (chain_printed (leave_printed hn hu) (Erase.binary hn hp))

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Route
section

/-! Split off an entire child of a printed gate sequence, including
its width, arm orientations, physical wire map and ordinary cost.
Both residual gate generators work without reading the child gates. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.RecursiveCompiler
open Model Model.Generation QueryPhysical EffectiveLibraryBits SmallUniform
open InteractionLayerNext (Printed chain)
open SmallEraseTM (parameters)
open MainSwap.Direct (Route)
abbrev Program := ℕ → Σ n, Circuit n

structure Located (E U : Program) (inv : Bool) where
  pre : ∀ i, Circuit (U i).1
  post : ∀ i, Circuit (U i).1
  route : ∀ i, Route (E i).1 (U i).1
  offset : ℕ → ℕ
  width : Fast (fun i => (U i).1)
  ordinary₁ : Uniform parameters _ pre
  ordinary₂ : Uniform parameters _ post
  addr : Fast offset
  wire : ∀ i j, ((route i).index j).val = offset i+j.val
  real : ∀ i, (route i).mirroredBit = false
  sign : ∀ i, (route i).reverse = inv
  eq : ∀ i, (U i).2 = pre i ++ (route i).apply (E i).2 ++ post i

namespace Located
variable {E U V : Program} {b : Bool} {p f : ℕ → ℕ}

def at_root (h : Fast (fun i => (E i).1)) : Located E E false where
  pre := fun _ => []
  post := fun _ => []
  route := fun _ => Route.start
  offset := fun _ => 0
  width := h
  ordinary₁ := InteractionLayerNext.print_nil h
  ordinary₂ := InteractionLayerNext.print_nil h
  addr := fast_const _
  wire := by intro i j; exact (Nat.zero_add _).symm
  real := fun _ => rfl
  sign := fun _ => rfl
  eq := by intro i; simp [Route.apply]

def after (r : Located E U b) (h : Printed V) :
    Located E (fun i => chain (U i) (V i)) b where
  pre := fun i => widen (le_max_left _ _) (r.pre i)
  post := fun i => widen (le_max_left _ _) (r.post i) ++ widen (le_max_right _ _) (V i).2
  route := fun i => .push (r.route i) (widenLayout (le_max_left _ _))
  offset := r.offset
  width := max_fast r.width h.1
  ordinary₁ := widen_uniform r.ordinary₁ (max_fast r.width h.1) (fun _ => le_max_left _ _)
  ordinary₂ := TMAdjoint.uniform_append
    (widen_uniform r.ordinary₂ (max_fast r.width h.1) (fun _ => le_max_left _ _))
    (widen_uniform h.2.1 (max_fast r.width h.1) (fun _ => le_max_right _ _))
  addr := r.addr
  wire := r.wire
  real := r.real
  sign := r.sign
  eq := by
    intro i
    simp only [chain,r.eq i,widen,Control.place,List.map_append,Route.apply,List.append_assoc]
    exact (List.append_assoc _ _ _).symm

def before (r : Located E U b) (h : Printed V) :
    Located E (fun i => chain (V i) (U i)) b where
  pre := fun i => widen (le_max_left _ _) (V i).2 ++ widen (le_max_right _ _) (r.pre i)
  post := fun i => widen (le_max_right _ _) (r.post i)
  route := fun i => .push (r.route i) (widenLayout (le_max_right _ _))
  offset := r.offset
  width := max_fast h.1 r.width
  ordinary₁ := TMAdjoint.uniform_append
    (widen_uniform h.2.1 (max_fast h.1 r.width) (fun _ => le_max_left _ _))
    (widen_uniform r.ordinary₁ (max_fast h.1 r.width) (fun _ => le_max_right _ _))
  ordinary₂ := widen_uniform r.ordinary₂ (max_fast h.1 r.width) (fun _ => le_max_right _ _)
  addr := r.addr
  wire := r.wire
  real := r.real
  sign := r.sign
  eq := by
    intro i
    simp only [chain,r.eq i,widen,Control.place,List.map_append,Route.apply,List.append_assoc]
    erw [List.append_assoc,List.append_assoc]

def carry (r : Located E U b) (hp : Fast p) : Located E (fun i => leave (p i) (U i)) b where
  pre := fun i => SchurControl.carry (p i) (r.pre i)
  post := fun i => SchurControl.carry (p i) (r.post i)
  route := fun i => .push (r.route i) (GridFlagAux.turn (Control.flat (p i) _))
  offset := fun i => p i+r.offset i
  width := nplus hp r.width
  ordinary₁ := carry_uniform r.ordinary₁ hp
  ordinary₂ := carry_uniform r.ordinary₂ hp
  addr := nplus hp r.addr
  wire := by
    intro i j
    change p i + ((r.route i).index j).val = _
    rw [r.wire,Nat.add_assoc]
  real := r.real
  sign := r.sign
  eq := by
    intro i
    simp only [leave,SchurControl.carry,r.eq i,Control.place,List.map_append,Route.apply]
    rfl

def inverse (r : Located E U b) :
    Located E (fun i => InteractionLayerNext.Rows.directed (U i) true) (!b) where
  pre := fun i => dagger (r.post i)
  post := fun i => dagger (r.pre i)
  route := fun i => .inverse (r.route i)
  offset := r.offset
  width := r.width
  ordinary₁ := TMAdjoint.uniform_dagger r.ordinary₂
  ordinary₂ := TMAdjoint.uniform_dagger r.ordinary₁
  addr := r.addr
  wire := r.wire
  real := r.real
  sign := fun i => congrArg Bool.not (r.sign i)
  eq := by
    intro i
    simp only [InteractionLayerNext.Rows.directed,if_true,r.eq i,dagger,List.reverse_append,List.map_append,
      Route.apply,List.append_assoc]
    exact (List.append_assoc _ _ _).symm

def reindex (r : Located E U b) (hf : Fast f) : Located (E ∘ f) (U ∘ f) b where
  pre := fun i => r.pre (f i)
  post := fun i => r.post (f i)
  route := fun i => r.route (f i)
  offset := r.offset ∘ f
  width := r.width.comp hf
  ordinary₁ := uniform_reindex r.ordinary₁ hf
  ordinary₂ := uniform_reindex r.ordinary₂ hf
  addr := r.addr.comp hf
  wire := fun i => r.wire (f i)
  real := fun i => r.real (f i)
  sign := fun i => r.sign (f i)
  eq := fun i => r.eq (f i)

def plug (r : Located E U b) (i : ℕ) (x : Circuit (E i).1) :=
  r.pre i ++ (r.route i).apply x ++ r.post i

theorem print (r : Located E U b) (hw : Fast (fun i => (E i).1))
    {C : ∀ i, Circuit (E i).1} (hc : Uniform parameters _ C) :
    Printed (fun i => ⟨(U i).1,r.plug i (C i)⟩) := by
  have h : Printed (fun i => ⟨(E i).1,C i⟩) := ⟨hw,hc,TMAdjoint.uniform_dagger hc⟩
  have h₁ : Fast (fun i => (r.route i).mirroredBit) := by
    simp only [r.real]
    exact fast_const _
  have h₂ : Fast (fun i => (r.route i).reverse) := by
    simp only [r.sign]
    exact fast_const _
  have t := Route.print h r.width r.route (fun i j => r.offset i+j)
    (nplus (r.addr.comp (fast_id (α:=ℕ × ℕ)).fst) (fast_id (α:=ℕ × ℕ)).snd) r.wire h₁ h₂
  have p := TMAdjoint.uniform_append (TMAdjoint.uniform_append r.ordinary₁ t.2.1) r.ordinary₂
  exact ⟨r.width,p,TMAdjoint.uniform_dagger p⟩

theorem length (r : Located E U b) (i : ℕ) :
    (U i).2.length = (r.pre i).length+(E i).2.length+(r.post i).length := by
  rw [r.eq i,List.length_append,List.length_append,Route.length]

theorem billed (r : Located E U b) (i k : ℕ) {lib : Library} (h : lib (E i).1 k (E i).2) :
    Billed (Extended lib) (U i).2 ((r.pre i).length+(r.post i).length) [k] := by
  rw [r.eq i]
  have a := (Billed.gates (lib:=Extended lib) (r.pre i)).seq (.call ((r.route i).billed h))
  simpa only [Nat.add_zero,List.nil_append,List.append_nil] using a.seq (.gates (r.post i))

end Located
end FourierSchur.RecursiveCompiler

end
end

-- Ordering Circuit Half
section

/-! The packed halving circuit takes precisely the same data as the
length-coherent deformation columns. The old layout is compared as a
change of coordinates on vectors. Its permutation is never printed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model PulseRoutePlace
open InitLaunch (Domain)
open CutWidthProjection (Inputs)
open RowHalving (amplitude liftLabel)
open RowHalvingPrint (state shrink room pairBits)
open EffectiveLibraryBits
open scoped Classical Matrix
variable {M d w r j B b P : ℕ} {ε s t A C L : ℝ}

theorem enc_eq (hd : 2 ≤ d) (a : HalfRoute.Ix M d) :
    RowHalvingPrint.enc M hd a = pair (by omega : 1 ≤ d) a.1 a.2.1 a.2.2 := by
  rw [pair_code]
  rfl

theorem half_eq (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r w) :
    transport (order M d).symm (HalfPhysical.state hd hr t x) = state hd hr t x := by
  simp only [HalfPhysical.state,state,SignPost.load_eq,map_sum,map_smul,
    transport_ket,Equiv.symm_symm,HalfRoute.enc_apply,enc_eq]
  apply Finset.sum_congr rfl
  intro z _
  have e := pair_eq (by omega : 1 ≤ d) z.1 z.2.1 z.2.2
  simp only [RectOne.variableWord,dif_pos hd] at e
  rw [e]
  rfl

theorem half_columns (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r w) :
    state hd hr t x =
      ∑ p : Inputs M r w, amplitude x p •
        column (by omega : 1 ≤ d) t (liftLabel hr p) := by
  rw [← half_eq,RowHalving.state_columns]
  simp only [map_sum,map_smul,column_eq]
  rfl

theorem half_input (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r w) :
    state hd hr 1 x =
      ∑ p : Inputs M r w, amplitude x p •
        output (by omega : 1 ≤ d) (AppendPort.label (liftLabel hr p)) := by
  simp only [output_label,half_columns]
  rfl

theorem half_norm (hd : 2 ≤ d) (hr : r ≤ d) (ht : 0 < t) (x : Domain M r w) :
    ‖state hd hr t x‖ = 1 := by
  exact (congrArg (fun v : Space (pairSize M d) => ‖v‖) (half_eq hd hr t x).symm).trans
    (((transport (order M d).symm).norm_map _).trans (RowHalving.state_norm hd hr ht x))

theorem half_action (hd : 2 ≤ d) (hr : r ≤ d) {c : Circuit P}
    (hc : PortAction c (column (M:=M) (w:=w) (by omega : 1 ≤ d) s)
      (column (by omega : 1 ≤ d) t) ε) :
    PortAction c (fun x : Domain M r w => state hd hr s x) (state hd hr t) ε := by
  let X (u : ℝ) (x : Domain M r w) : Space (pairSize M d) :=
    ∑ p, amplitude x p • column (by omega : 1 ≤ d) u (liftLabel hr p)
  have e (u : ℝ) : (fun x : Domain M r w => state hd hr u x) = X u :=
    funext (half_columns hd hr u)
  change PortAction c (fun x : Domain M r w => state hd hr s x)
    (fun x : Domain M r w => state hd hr t x) ε
  rw [e s,e t]
  suffices he : PortAction c (X s) (X t) ε from he
  obtain ⟨hi,ho,hc⟩ := hc
  refine ⟨hi,ho,?_⟩
  intro I inst f a
  have h := hc (I × Inputs M r w) (fun z => liftLabel hr z.2)
    (fun z => a z.1 * amplitude (f z.1) z.2)
  simp only [X,Finset.smul_sum,smul_smul,Fintype.sum_prod_type] at h ⊢
  exact h

theorem half_error (hd : 2 ≤ d) (hr : r ≤ d) {c : Circuit P}
    (hc : PortAction c (column (M:=M) (w:=w) (by omega : 1 ≤ d) s)
      (column (by omega : 1 ≤ d) t) ε) (hs : 0 < s)
    (h : pairBits M d ≤ P) (x : Domain M r w) :
    ‖run c (ReachPad h (state hd hr s x)) - ReachPad h (state hd hr t x)‖ ≤ ε := by
  obtain ⟨_,_,he⟩ := half_action hd hr hc
  have e := (he Unit (fun _ => x) (fun _ => 1)).2
  simpa only [Fintype.sum_unique,one_smul,half_norm hd hr hs,mul_one] using e

def halfGate (hm : 1 ≤ M) (j : ℕ) : Σ n, Circuit n :=
  ⟨room M (2*j) j,shrink hm (2*j) j⟩

theorem halfGate_printed {m J : ℕ → ℕ} (hm : ∀ q, 1 ≤ m q) (hM : Fast m) (hj : Fast J) :
    Printed (fun q => halfGate (hm q) (J q)) := by
  have hd := SmallUniform.nprod (fast_const 2) hj
  have ht := RowHalvingPrint.shrink_print hM hd hj hm
  exact ⟨SmallUniform.nplus (SmallUniform.nplus (RowHalvingPrint.pairBits_fast hM hd)
    (RowHalvingPrint.pairBits_fast hM hj)) (fast_const 3),ht,TMAdjoint.uniform_dagger ht⟩

theorem halfGate_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N D : ℕ}
    {H : ℝ} (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 2*j+M ≤ 2^b) :
    Trace V lib N M (2*j) D (48*M*(b+1)) H (halfGate hm j) [] := by
  obtain ⟨hw,hc⟩ := RowHalvingPrint.shrink_cost hm hj hb
  exact Trace.gates _ (hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) hc

theorem halfGate_both (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (x : Domain M r w)
    (hi : pairBits M (2*j) ≤ (halfGate hm j).1) (ho : pairBits M j ≤ (halfGate hm j).1) :
    let u := ReachPad hi (state (by omega : 2 ≤ 2*j) (by omega) (InitDecay.parameter B j L) x)
    let v := ReachPad ho (state hj (by omega) (InitDecay.parameter B j L) x)
    ‖run (halfGate hm j).2 u - v‖ ≤ Real.exp (-A*L) ∧
      ‖run (dagger (halfGate hm j).2) v - u‖ ≤ Real.exp (-A*L) := by
  have h := RowHalvingPrint.shrink_error hm hj hb hr ha hc hl hM x hi ho
  refine ⟨h,?_⟩
  rw [run_dagger,← (run (halfGate hm j).2).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

end FourierSchur.InteractionLayerNext.Order

end
end

-- Recursive Compiler Enc
section

/-! The ordered rectangular interface on the actual Fourier packet,
equivalently indexed by all bounded-width tableau pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct
open Model NandCompiler
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (output output_label column)
open CutWidthProjection (Inputs)
open AppendPort (label)
open RecursionNodeResize (asInput)

def Enc (E : Σ n, Circuit n) (M d v : ℕ) (hd : 1 ≤ d) (ε : ℝ) : Prop :=
  PortAction E.2 (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q)) (output hd) ε

namespace Enc
variable {M d v : ℕ} {hd : 1 ≤ d} {ε : ℝ} {E : Σ n, Circuit n}

theorem inputs (h : Enc E M d v hd ε) :
    PortAction E.2 (fun q : Inputs M d v => ket (RectEncoder.input (label q)))
      (column hd 1) ε := by
  unfold Enc at h
  simpa only [Function.comp_def,output_label] using h.reindex label

theorem of_inputs (h : PortAction E.2
    (fun q : Inputs M d v => ket (RectEncoder.input (label q))) (column hd 1) ε) :
    Enc E M d v hd ε := by
  have e : column (M:=M) (w:=v) hd 1 = output hd ∘ label :=
    funext (fun i => (output_label hd i).symm)
  rw [e] at h
  exact h.reindex asInput

theorem decode (h : Enc E M d v hd ε) :
    PortAction (dagger E.2) (column hd 1)
      (fun q : Inputs M d v => ket (RectEncoder.input (label q))) ε :=
  h.inputs.symm

theorem iff_decoder :
    Enc E M d v hd ε ↔ PortAction (dagger E.2) (column hd 1)
      (fun q : Inputs M d v => ket (RectEncoder.input (label q))) ε := by
  refine ⟨decode,fun h => of_inputs ?_⟩
  have e := h.symm
  rw [TMAdjoint.involutive] at e
  exact e

end Enc
end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Supplier
section

/-! A finite ordered rectangular supplier. The order change is paid
explicitly; deleting unused ancillas bounds the register on which the
surrounding printed insertion acts. No claim of uniformity for a
classically chosen narrow witness is needed here. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Supplier
open Model SmallUniform
open RectShift (Move exact_move)
open PulseRoutePlace (transport transport_ket)
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (pairSize output order)
open NandCompiler (ket)
abbrev Body := Σ n, Circuit n
open RowRecursionChild (Encoder)
open SchurSlice (W)
variable {n m d v M : ℕ} {g δ : ℝ} {X : Type} {x : X → Space n} {y : X → Space m}

def taps (e : Fin n ≃ Fin m) (i : ℕ) : ℕ :=
  if hi : i<m then (e.symm ⟨i,hi⟩).val else 0
theorem safe (e : Fin n ≃ Fin m) : Accepts (n+2) m (taps e) := by
  intro i hi
  rw [taps,dif_pos hi]
  exact (e.symm ⟨i,hi⟩).isLt.trans_le (Nat.le_add_right _ _)
theorem send (e : Fin n ≃ Fin m) (a : Bits n) :
    (tapRule (safe e)).Maps a (a ∘ e.symm) := by
  intro v h _ i
  change v (taps e i.val) = a (e.symm i)
  rw [taps,dif_pos i.isLt]
  simpa only [Nat.zero_add] using h (e.symm i)

def price (n m : ℕ) := 48+n+2*m
theorem permute (e : Fin n ≃ Fin m) (hn : 0<n) (hm : 0<m) (x : X → Space n) :
    Move x (fun i => transport e (x i)) (price n m) 0 := by
  have a : n ≤ n+m+2+1 := by omega
  have b : m ≤ n+m+2+1 := by omega
  let c : Circuit (n+m+2+1) := wireBridge (tapRule (safe e)) (tapRule (safe e.symm))
    hn hm (Nat.lt_succ_self _)
  have f : c.length ≤ price n m := (wireBridge_fee (tapRule (safe e)) (tapRule (safe e.symm))
    hn hm (Nat.lt_succ_self _)).2
  have h (z : Bits n) : run c (ReachPad a (ket z)) = ReachPad b (transport e (ket z)) := by
    rw [transport_ket]
    refine wireBridge_run hn hm (Nat.lt_succ_self _) a b (send e z) ?_
    have hr := send e.symm (z ∘ e.symm)
    have eq : (z ∘ e.symm) ∘ e.symm.symm = z := by funext i; simp
    rw [eq] at hr
    exact hr
  refine exact_move ⟨_,a,b,by unfold price; omega,by unfold price; omega,c,f,?_⟩
  intro i
  calc
    _ = run c (ReachPad a (∑ z, x i z • ket z)) :=
      congrArg (fun u => run c (ReachPad a u)) (NandCompiler.expand (x i)).symm
    _ = ReachPad b (transport e (∑ z, x i z • ket z)) := by
      simp only [map_sum,map_smul,h]
    _ = _ := congrArg (fun u => ReachPad b (transport e u)) (NandCompiler.expand (x i))

theorem trim (h : Move x y g δ) :
    ∃ p : Body, PortAction p.2 x y δ ∧ (p.2.length : ℝ) ≤ g ∧ p.1 ≤ max n m+2*p.2.length := by
  obtain ⟨N,a,b,c,hc,hx⟩ := h.circuit
  have z := max_le a b
  obtain ⟨l,hl,_,e,he,hcover⟩ := PulseSlot.Visit.directory z c
  obtain ⟨q,hq⟩ := PulseSlot.Visit.trim hcover
  have ha := le_max_left n m
  have hb := le_max_right n m
  have hk := Nat.le_add_right (max n m) l
  refine ⟨⟨_,q⟩,⟨ha.trans hk,hb.trans hk,?_⟩,?_,?_⟩
  · intro I inst f g'
    refine ⟨h.iso f g',?_⟩
    have t := hq.defect_norm he (ReachPad ha (∑ i, g' i • x (f i)))
      (ReachPad hb (∑ i, g' i • y (f i)))
    rw [← ReachPad_add,PulseCompact.defect] at t
    simp only [ReachPad_comp] at t
    exact t.trans_le (hx f g')
  · exact (congrArg (fun l : ℕ => (l:ℝ)) hq.size.symm).trans_le hc
  · exact Nat.add_le_add_left (hl.trans_eq (congrArg (2*·) hq.size)) _

def fee (M d : ℕ) : ℕ := price (RectRegisters.A M d + RectRegisters.A M d) (pairSize M d)
theorem encoder (hm : 1 ≤ M) (hd : 1 ≤ d)
    (he : Move (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (RectEncoder.output hd) g δ) :
    ∃ q : Body, Enc q M d v hd δ ∧ (q.2.length:ℝ) ≤ g + fee M d ∧
      q.1 ≤ max (W M) (pairSize M d)+2*q.2.length := by
  have h : 0 < pairSize M d := RowHalvingPrint.pair_pos hm d
  have f := he.trans (permute (order M d).symm (h.trans_eq (InteractionLayerNext.Order.pairSize_eq M d))
    h (RectEncoder.output hd))
  simp only [InteractionLayerNext.Order.output_eq,add_zero] at f
  exact trim f

theorem rectangular (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {M d v L : ℕ} {g : ℝ}, 1 ≤ M → M ≤ d*v →
    2 ≤ d → 1 ≤ v → 1 ≤ (L:ℝ) → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    (GateBounds.narrow Main.data (d*v) v).has g (RowRecursionPrice.tolerance A L/80) →
    ∀ hd : 1 ≤ d, ∃ q : Body, Enc q M d v hd (RowRecursionPrice.tolerance A L) ∧
      (q.2.length:ℝ) ≤ MainPhysical.childFee M d v L g C c + fee M d ∧
      q.1 ≤ max (W M) (pairSize M d)+2*q.2.length := by
  obtain ⟨C,c,u⟩ := MainPhysical.child_device A B ha
  refine ⟨C,c,?_⟩
  intro M d v L g hm hM hd hv hL hB hG hp
  have f := u (M:=M) hd hv hL hB hG hp
  unfold Encoder RowRecursionChild.cap at f
  rw [min_eq_left hM] at f
  exact encoder hm hp f

end FourierSchur.RecursiveCompiler.Direct.Supplier

end
end

-- Recursive Compiler Calls
section

/-! The common order-physical supplier is specialized to all four
occurrences of Algorithm 5.2, keeping the width bill on each circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Calls
open Model InteractionLayerNext QueryPhysical
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input delta width retained changes deformation tolerance)
open MainPhysical (Ordered)
open MainPhysical.Ports (Flow Entry)
open TransformReduction (Machine)
variable {V T : Machine} {M d u s w L K t e G R N : ℕ} {c : Σ n, Circuit n}
    {A θ ε δ : ℝ} {lib : Library}

theorem four {X Y : Type} {P : X → Y → Prop} {a b c d : X} {i j k l : Y}
    (h : List.Forall₂ P [a,b,c,d] [i,j,k,l]) : P a i ∧ P b j ∧ P c k ∧ P d l := by
  cases h with
  | cons h₁ h =>
    cases h with
    | cons h₂ h =>
      cases h with
      | cons h₃ h =>
        cases h with
        | cons h₄ _ => exact ⟨h₁,h₂,h₃,h₄⟩

theorem positive (h : ∀ hd : 1 ≤ d, Flow c M d w hd θ ε false)
    (n : ℕ) (hn : n=d) (hd : 1 ≤ n) :
    PortAction c.2 (Order.column (M:=M) (w:=w) hd 1) (Order.column hd θ) ε := by
  subst n
  obtain ⟨i,h⟩ := h hd
  exact ⟨i,i,fun I _ f a => ⟨(h I f a).1,(h I f a).2.1⟩⟩

theorem negative (h : ∀ hd : 1 ≤ d, Flow c M d w hd θ ε true)
    (n : ℕ) (hn : n=d) (hd : 1 ≤ n) :
    PortAction c.2 (Order.column (M:=M) (w:=w) hd θ) (Order.column hd 1) ε := by
  subst n
  obtain ⟨i,h⟩ := h hd
  exact ⟨i,i,fun I _ f a => ⟨(h I f a).1,(h I f a).2.1⟩⟩

def price (T : Machine) (i z : ℕ) := (execute T i z).2.length + 6*(execute T i z).1

def Family (x : Input L M u s w) (T : Machine) (N : ℕ) (ε : ℝ) : Prop :=
  let z := pack N L M u s w
  let b := 2*delta L u
  let r := retained L u
  let c := b+(s-u)
  let v := width M u w
  let t := AppendInsert.parameter L (delta L u)
  let hb : 1 ≤ b := by have := (RowRecursionPrice.cut_ok x).2.1; unfold b; omega
  let hc : 1 ≤ c := by unfold c; omega
  let ha : 1 ≤ r+b := by omega
  let hf : 1 ≤ r+c := by omega
  PortAction (execute T 0 z).2 (Order.column (M:=M) (w:=w) ha 1) (Order.column ha t) ε ∧
  PortAction (execute T 1 z).2 (Order.column (M:=M) (w:=v) hb t) (Order.column hb 1) ε ∧
  PortAction (execute T 2 z).2 (Order.column (M:=M) (w:=v) hc 1) (Order.column hc t) ε ∧
  PortAction (execute T 3 z).2 (Order.column (M:=M) (w:=w) hf t) (Order.column hf 1) ε

theorem installed (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ) :
    let z := pack N L M u s w
    Family x T N (tolerance A L) ∧
    price T 0 z + price T 1 z + price T 2 z + price T 3 z ≤
      4*(M*N^e)*(1+R) + 24*(M*N^e) := by
  obtain ⟨_,cost,_,bills,_,_,p⟩ := MainPhysical.Ports.audit ht hT hn x ha hA hm hs hg hi
  simp only [List.map_cons,List.map_nil] at p
  unfold changes at p
  rw [RowRecursionPrice.parameter_eq] at p
  obtain ⟨a,b,c,f⟩ := four p
  obtain ⟨h0,h2,h3,_,_⟩ := RowRecursionPrice.dimensions x
  have h1 := (RowRecursionPrice.cut_ok x).2.1
  intro z
  refine ⟨⟨positive a.2 _ h0 (by omega),negative b.2 (2*delta L u) rfl (by omega),
    positive c.2 _ h2 (by omega),negative f.2 _ h3 (by omega)⟩,?_⟩
  have e₁ := a.1.1
  have e₂ := b.1.1
  have e₃ := c.1.1
  have e₄ := f.1.1
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cost
  unfold price z
  omega

end FourierSchur.RecursiveCompiler.Calls

end
end

-- Recursive Compiler Resize
section

/-! A capacity change on both packed words, including their length
fields and every letter. Inactive positions are regenerated from the
zero tap and are checked during the reverse pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Resize
open Model SmallUniform
open RowRecursionPrint (bits)
open RowRecursionPrint.Heads (span header pair)
open NandCompiler (ket)
open BitCircuit (code)
open Tableaux (Word)
open LabelConversion (Packed)
variable {M N p d k a z : ℕ} {v : ℕ → Bool}

abbrev size (p M d : ℕ) := span p (M*Nat.clog 2 d) (bits M)
def payload (hd : 2 ≤ d) (M : ℕ) (x : Word k d) : Bits (M*Nat.clog 2 d) :=
  code (⟨fun i : Fin M => if h : i.val < k then x ⟨i,h⟩ else ⟨0,by omega⟩⟩ : Packed M (Fin d))
def data (hd : 2 ≤ d) (M : ℕ) (l : Bits p) (x y : Word k d) : Bits (size p M d) :=
  pair (bits M) l k k (payload hd M x) (payload hd M y)

theorem payload_bit (hd : 2 ≤ d) (x : Word k d) (i : Fin M) (b : Fin (Nat.clog 2 d)) :
    payload hd M x (finProdFinEquiv (i,b)) =
      if h : i.val < k then (x ⟨i,h⟩).val.testBit b.val else false := by
  let f : Fin M → Fin d := fun j => if h : j.val < k then x ⟨j,h⟩ else ⟨0,by omega⟩
  have e := (SchurCode.pack_bit (fun i => code (f i)) i b).trans (fin_numbered (f i) b)
  refine e.trans ?_
  unfold f
  split <;> simp

theorem read_payload (hd : 2 ≤ d) (x : Word k d) (hk : k ≤ M)
    (hz : FixedPair v z) (hx : AtBits v a (payload hd M x)) (N : ℕ) :
    Reads v (zeroHigh z (M*Nat.clog 2 d) (fun j => a+j)) (payload hd N x) := by
  intro j
  obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin N × Fin (Nat.clog 2 d) ≃
    Fin (N*Nat.clog 2 d)).surjective j
  rw [zeroHigh,payload_bit]
  by_cases hi : i.val < M
  · let u : Fin M := ⟨i,hi⟩
    have he := hx (finProdFinEquiv (u,b))
    rw [payload_bit] at he
    rw [if_pos (show (finProdFinEquiv (i,b)).val < M*Nat.clog 2 d from
      (finProdFinEquiv (u,b)).isLt)]
    exact he
  · have hg : M*Nat.clog 2 d ≤ (finProdFinEquiv (i,b)).val := by
      change _ ≤ b.val + Nat.clog 2 d*i.val
      rw [Nat.mul_comm M]
      exact (Nat.mul_le_mul_left _ (by omega : M ≤ i.val)).trans (Nat.le_add_left _ _)
    rw [if_neg (not_lt.mpr hg),dif_neg (by omega : ¬i.val < k),hz.1]

def field (z a M N d : ℕ) :=
  joinAt (bits N) (zeroHigh z (bits M) (fun i => a+i))
    (zeroHigh z (M*Nat.clog 2 d) (fun i => a+bits M+i))

theorem safe (ha : a+bits M+M*Nat.clog 2 d ≤ z) (N : ℕ) :
    Accepts (z+2) (bits N+N*Nat.clog 2 d) (field z a M N d) :=
  join_safe (zeroHigh_safe (by omega) ((seq_at a (bits M)).weaken (by omega)) _)
    (zeroHigh_safe (by omega) ((seq_at (a+bits M) _).weaken (by omega)) _)

theorem field_run (hd : 2 ≤ d) (x : Word k d) (hk : k ≤ M)
    (hz : FixedPair v z) (hx : AtBits v a (header (bits M) k (payload hd M x))) (N : ℕ) :
    Reads v (field z a M N d) (header (bits N) k (payload hd N x)) := by
  obtain ⟨hh,hx⟩ := at_join.mp hx
  have ht : Encodes v (bits M) (fun j => a+j) k := fun j hj => hh ⟨j,hj⟩
  have hk' : k < 2^bits M := (Nat.lt_succ_of_le hk).trans_le (Nat.le_pow_clog (by decide) _)
  have he := zeroHigh_nat hk' hz ht (bits N)
  exact Reads.joined (x:=fun i : Fin (bits N) => k.testBit i.val)
    (fun i => he i.val i.isLt) (read_payload hd x hk hz hx N)

def directed (p M N d : ℕ) : WireRule (size p M d) (size p N d) 2 where
  rows := firstPair
  taps := joinAt p id (joinAt (bits N+N*Nat.clog 2 d) (field (size p M d) p M N d)
    (field (size p M d) (p+(bits M+M*Nat.clog 2 d)) M N d))
  live := firstPair_safe _
  before := join_safe ((seq_safe p).weaken (by unfold size span; omega))
    (join_safe (safe (by unfold size span; omega) _) (safe (by unfold size span; omega) _))

theorem send (hd : 2 ≤ d) (hk : k ≤ M) (N : ℕ) (l : Bits p) (x y : Word k d) :
    (directed p M N d).Maps (data hd M l x y) (data hd N l x y) := by
  intro v hv hr
  obtain ⟨ht,hxy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hxy
  obtain ⟨hx,hy⟩ := at_join.mp hxy
  have hz := firstPair_run hr
  exact (reads_seq ht).joined ((field_run hd x hk hz hx N).joined (field_run hd y hk hz hy N))

def bank (p M N d : ℕ) := size p M d + size p N d + 2 + 1
def circuit (hp : 0<p) (M N d : ℕ) : Circuit (bank p M N d) :=
  wireBridge (directed p M N d) (directed p N M d)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)

theorem silent (hp : 0<p) (M N d : ℕ) : quiet (circuit hp M N d) :=
  quiet_wireBridge (directed p M N d) (directed p N M d)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)
theorem cost (hp : 0<p) (M N d : ℕ) :
    (circuit hp M N d).length ≤ 48+size p M d+2*size p N d :=
  (wireBridge_fee (directed p M N d) (directed p N M d)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)).2
theorem left (p M N d : ℕ) : size p M d ≤ bank p M N d := by unfold bank; omega
theorem right (p M N d : ℕ) : size p N d ≤ bank p M N d := by unfold bank; omega

theorem action (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (hj : k ≤ N) (l : Bits p) (x y : Word k d) :
    run (circuit hp M N d) (ReachPad (left p M N d) (ket (data hd M l x y))) =
      ReachPad (right p M N d) (ket (data hd N l x y)) :=
  wireBridge_run (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _))
    (Nat.lt_succ_self _) (left p M N d) (right p M N d)
    (send hd hk N l x y) (send hd hj M l x y)

end FourierSchur.RecursiveCompiler.Resize

end
end

-- Recursive Compiler Resize TM
section

/-! Random access to both directions of the packed capacity converter. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Resize
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast digit_fast)
open RowRecursionPrint.Heads (span_fast)
variable {P M N D Z A : ℕ → ℕ}

theorem size_fast (p : Fast P) (m : Fast M) (d : Fast D) :
    Fast (fun q => size (P q) (M q) (D q)) :=
  span_fast p (nprod m (digit_fast d)) (bits_fast m)
theorem bank_fast (p : Fast P) (m : Fast M) (n : Fast N) (d : Fast D) :
    Fast (fun q => bank (P q) (M q) (N q) (D q)) :=
  nplus (nplus (nplus (size_fast p m d) (size_fast p n d)) (fast_const 2)) (fast_const 1)
theorem field_fast (z : Fast Z) (a : Fast A) (m : Fast M) (n : Fast N) (d : Fast D) :
    TableBits (fun q => field (Z q) (A q) (M q) (N q) (D q)) :=
  joinAt_fast (bits_fast n)
    (zeroHigh_fast z (bits_fast m) (S:=fun q j => A q+j) (fun {_} hi => nplus a hi))
    (zeroHigh_fast z (nprod m (digit_fast d)) (S:=fun q j => A q+bits (M q)+j)
      (fun {_} hi => nplus (nplus a (bits_fast m)) hi))

theorem directed_print (p : Fast P) (m : Fast M) (n : Fast N) (d : Fast D) :
    WireRule.Printed (fun q => directed (P q) (M q) (N q) (D q)) := by
  have hp := p.comp TMPair.unpair.fst
  have hm := m.comp TMPair.unpair.fst
  have hn := n.comp TMPair.unpair.fst
  have hd := d.comp TMPair.unpair.fst
  have hz := size_fast hp hm hd
  have ha := nplus hp (nplus (bits_fast hm) (nprod hm (digit_fast hd)))
  have hb := nplus (bits_fast hn) (nprod hn (digit_fast hd))
  exact ⟨firstPair_fast,joinAt_fast hp (A:=fun _ => id) (fun {_} hi => hi)
    (joinAt_fast hb (field_fast hz hp hm hn hd) (field_fast hz ha hm hn hd))⟩

theorem print (p : Fast P) (m : Fast M) (n : Fast N) (d : Fast D) (hp : ∀ q, 0<P q) :
    Uniform parameters (fun q => bank (P q) (M q) (N q) (D q))
      (fun q => circuit (hp q) (M q) (N q) (D q)) :=
  wireBridge_print (size_fast p m d) (size_fast p n d) (fast_const 2)
    (bank_fast p m n d) (directed_print p m n d) (directed_print p n m d)
    (fun q => (hp q).trans_le (Nat.le_add_right _ _))
    (fun q => (hp q).trans_le (Nat.le_add_right _ _)) (fun _ => Nat.lt_succ_self _)

end FourierSchur.RecursiveCompiler.Resize

end
end

-- Recursive Compiler Ordinals
section

/-! Raw tableau rows and the segmented count. The physical rank scan
recovers exactly the original columns, including repeated visits to a row. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open HeckeEncoding (Labels)
open RowRecursionPath (column_visit path_at path_pad)
open RowExtensionPrinter (packet span)
open RowRecursionPrint (bits bits_fast)
open RowRecursionSplit (Coded Rotate)
open AppendRoute (path)
open OriginalAlphabet
open PulseRoute (earlier rank)
open CutRatioDelete (row)
open BottomSort (rowAt)
open Tableaux (col)
variable {M d k n a : ℕ} {v : ℕ → Bool}

def letters (hk : k≤M) (p : Labels k d) (b : Bool) (i : Fin M) : Fin (M+1) :=
  if h : i.val < k then
    Fin.castLE (hk.trans (Nat.le_succ M))
      (Tableaux.row ((PathMarginals.turn b p).2.1.val.symm ⟨i.val,h⟩))
  else 0

theorem live (hk : k≤M) (p : Labels k d) (b : Bool) (i : Fin M) (hi : i.val<k) :
    (letters hk p b i).val = row p b ⟨i.val,hi⟩ := by
  rw [letters,dif_pos hi]
  rfl

theorem padding (hk : k≤M) (p : Labels k d) (b : Bool) (i : Fin M) (hi : k ≤ i.val) :
    letters hk p b i = 0 := by
  rw [letters,dif_neg (not_lt.mpr hi)]

theorem coded (hd : d≤2*M) (hk : k≤M) (p : Labels k d) (b : Bool) :
    Coded 0 (M+1) ⟨k,Nat.lt_succ_of_le hk⟩ (letters hk p b) (path M p b) := by
  constructor
  · intro i hi
    change i.val<k at hi
    rw [Rotate,if_neg (Nat.not_lt_zero _),Nat.sub_zero,live hk p b i hi,path_at hd p b i hi]
  · intro i hi
    rw [padding hk p b i hi,path_pad p b i hi]
    exact ⟨rfl,rfl⟩

def columns (hk : k≤M) (p : Labels k d) (b : Bool) :=
  rank (fun j => LabelRankBits.widen (letters hk p b j))

theorem visit (hk : k ≤ M) (p : Labels k d)
    (b : Bool) (u : Fin k) :
    (columns hk p b (Fin.castLE hk u)).val =
      (col ((PathMarginals.turn b p).2.1.val.symm u)).val := by
  let x := fun j => LabelRankBits.widen (letters hk p b j)
  change (earlier x (Fin.castLE hk u)).card = _
  rw [← column_visit]
  symm
  have spec (j : Fin k) : (x (Fin.castLE hk j)).val =
      rowAt (PathMarginals.turn b p).2.1 j :=
    live hk p b (Fin.castLE hk j) j.isLt
  have match_row (j : Fin k) :
      x (Fin.castLE hk j) = x (Fin.castLE hk u) ↔
        rowAt (PathMarginals.turn b p).2.1 j = rowAt (PathMarginals.turn b p).2.1 u := by
    rw [← Fin.val_inj,spec,spec]
  refine Finset.card_bij (fun j _ => Fin.castLE hk j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,(match_row j).mpr hr⟩
  · exact fun _ _ _ _ e => Fin.ext (congrArg (Fin.val (n:=M)) e)
  · intro i hi
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hi).2
    let j : Fin k := ⟨i.val,lt_trans hl u.isLt⟩
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,(match_row j).mp hr⟩,rfl⟩

def entry (hk : k≤M) (p : Labels k d) (b : Bool) :=
  packet ⟨k,Nat.lt_succ_of_le hk⟩ (letters hk p b)
def pos (a M : ℕ) := wordAt (a+bits M) (bits M)
def fee (M : ℕ) := RankScan.fee M (bits M)
def list (n a M : ℕ) := RankScan.tape n M (bits M) (pos a M)
def result (n a M : ℕ) := RankScan.ports n M (bits M) (pos a M)

theorem ready (h : a+span M (M+1)≤n) : Available n M (bits M) (pos a M) := by
  intro i hi
  refine (wordAt_before (a+bits M) M (bits M) i hi).weaken ?_
  rw [Nat.add_assoc]
  exact h

theorem safe (h : a+span M (M+1)≤n) : Live n (fee M) (list n a M) :=
  RankScan.live (ready h)

theorem before (h : a+span M (M+1)≤n) :
    Available (n+fee M) M (bits M) (result n a M) :=
  RankScan.legible (ready h)

theorem read (hk : k≤M) (p : Labels k d) (b : Bool) (hx : AtBits v a (entry hk p b))
    (h : Runs n (fee M) (list n a M) v) (i : Fin M) :
    Encodes v (bits M) (result n a M i.val) (columns hk p b i).val := by
  have y := (at_join.mp hx).2
  have x : RankScan.values v (pos a M) (fun j => LabelRankBits.widen (letters hk p b j)) := by
    intro j
    exact (reads_word (fin_numbered (letters hk p b j))).mp
      (reads_packed_at (x:=(⟨letters hk p b⟩ : LabelConversion.Packed M (Fin (M+1)))) y j)
  exact RankScan.read x h i

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Cut
section

/-! Strict overflow stops before changing either the clock or the word.
All passing branches now carry exactly two capacity-N word registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RecursiveCompiler.Cut
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open RowExtensionPrinter
open Control (flat)
open ShuffleLift (slot)
open NandCompiler (ket)
open Tableaux (Word)
variable {M N d k p : ℕ}

abbrev letters (M d : ℕ) := M*Nat.clog 2 d
abbrev room (p M N d : ℕ) := max (Guard.work M p (letters M d)) (Resize.bank p M N d)
theorem before (p M N d : ℕ) : Resize.size p M d ≤ room p M N d :=
  (Resize.left _ _ _ _).trans (le_max_right _ _)
theorem after (p M N d : ℕ) : Resize.size p N d ≤ room p M N d :=
  (Resize.right _ _ _ _).trans (le_max_right _ _)
def child (hp : 0<p) (M N d : ℕ) : Circuit (room p M N d) :=
  widen (le_max_right _ _) (Resize.circuit hp M N d)
def gates (hp : 0<p) (M N d : ℕ) : Circuit (room p M N d+3) :=
  Guard.prepare N (le_max_left (Guard.work M p (letters M d)) (Resize.bank p M N d)) ++
    parkCircuit (child hp M N d) ++ finish (room p M N d)
theorem silent (hp : 0<p) (M N d : ℕ) : quiet (child hp M N d) :=
  quiet_widen _ (Resize.silent hp _ _ _)

theorem active (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (hj : k ≤ N) (l : Bits p) (x y : Word k d) :
    run (child hp M N d) (ReachPad (before p M N d) (ket (Resize.data hd M l x y))) =
      ReachPad (after p M N d) (ket (Resize.data hd N l x y)) := by
  have h := le_max_right (Guard.work M p (letters M d)) (Resize.bank p M N d)
  rw [child,← ReachPad_comp (Resize.left p M N d) h,widen_run,Resize.action hp hd hk hj,
    ReachPad_comp]

theorem action (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (N : ℕ) (l : Bits p) (x y : Word k d) :
    let j : Fin (M+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    let b := RowRecursion.overflow N j j
    let z := ReachPad (before p M N d) (ket (Resize.data hd M l x y))
    let u := ReachPad (after p M N d) (ket (Resize.data hd N l x y))
    let a := ReachPad ((before p M N d).trans (Nat.le_add_right _ 3)) (ket (Resize.data hd M l x y))
    run (gates hp M N d) a = slot (flat (room p M N d+2) 1) (fun _ => b)
      (ReachPad (Nat.le_add_right _ 2) (if b then z else u)) := by
  intro j b z u a
  have h := le_max_left (Guard.work M p (letters M d)) (Resize.bank p M N d)
  have e := Guard.prepare_run N h l j j (Resize.payload hd M x) (Resize.payload hd M y)
  change run (Guard.prepare N h) a = skipSlot (room p M N d) b z at e
  rw [gates,run_append,run_append,e,parkCircuit_run (silent hp M N d),finish_run]
  split
  · rfl
  · rename_i hb
    have hj : k ≤ N := ((RowRecursion.pass_spec ..).mp (Bool.eq_false_iff.mpr hb)).1
    rw [show run (child hp M N d) z = u from active hp hd hk hj l x y]

theorem passed (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (hj : k ≤ N) (l : Bits p) (x y : Word k d) :
    run (gates hp M N d) (ReachPad ((before p M N d).trans (Nat.le_add_right _ 3))
      (ket (Resize.data hd M l x y))) =
      ReachPad ((after p M N d).trans (Nat.le_add_right _ 3)) (ket (Resize.data hd N l x y)) := by
  let j : Fin (M+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have hb : RowRecursion.overflow N j j = false := (RowRecursion.pass_spec ..).mpr ⟨hj,hj⟩
  have e (z : Space (room p M N d+2)) : slot (flat (room p M N d+2) 1) (fun _ => false) z =
      ReachPad (Nat.le_add_right _ 1) z := by
    rw [← RowRecursion.empty_last,RowRecursionBoundary.branches,map_zero,add_zero]
  refine (action hp hd hk N l x y).trans ?_
  simp only [show RowRecursion.overflow N (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))
    ⟨k,Nat.lt_succ_of_le hk⟩ = false from hb,Bool.false_eq_true,if_false,e,ReachPad_comp]

theorem price (hp : 0<p) (M N d : ℕ) :
    (gates hp M N d).length ≤ 12*RowRecursionPrint.count (bits M)+3+
      29*(48+Resize.size p M d+2*Resize.size p N d) := by
  have he := (parkCircuit_fee (child hp M N d)).2
  have hc : (child hp M N d).length ≤ 48+Resize.size p M d+2*Resize.size p N d := by
    rw [child,widen_length]
    exact Resize.cost hp _ _ _
  have hf : (finish (room p M N d)).length ≤ 1 := BinaryQFT.switch_cost _ _
  have ht := Guard.test_fee M p (letters M d) N
  simp only [gates,Guard.prepare,List.length_append,route_length,widen_length]
  omega

section
variable {P L B D : ℕ → ℕ}
theorem room_fast (p : Fast P) (m : Fast L) (n : Fast B) (d : Fast D) :
    Fast (fun q => room (P q) (L q) (B q) (D q)) :=
  max_fast (Guard.work_fast m p (nprod m (digit_fast d))) (Resize.bank_fast p m n d)
theorem print (p : Fast P) (m : Fast L) (n : Fast B) (d : Fast D) (hp : ∀ q, 0<P q) :
    Uniform parameters (fun q => room (P q) (L q) (B q) (D q)+3)
      (fun q => gates (hp q) (L q) (B q) (D q)) := by
  have hw := room_fast p m n d
  have hs := nprod m (digit_fast d)
  have hc := Resize.print p m n d hp
  have h (q : ℕ) : Guard.work (L q) (P q) (letters (L q) (D q)) ≤
      room (P q) (L q) (B q) (D q) := le_max_left _ _
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform (Guard.test_print m p hs n) (nplus hw (fast_const 3))
      (fun q => (h q).trans (Nat.le_add_right _ 3)))
    (route_print (Guard.size_fast m p hs) hw (fun q => Guard.strict (h q))))
    (parkCircuit_print (widen_uniform hc hw (fun _ => le_max_right _ _))))
    (finish_print hw)
end

end FourierSchur.RecursiveCompiler.Cut

end
end

-- Recursive Compiler Frames
section

/-! Both coordinates of the two paths are the same at the terminal
insertion. Repack the actual Fourier register, including its first
length and all 4N coordinates, in a single reversible pass. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6150
noncomputable section
namespace FourierSchur.RecursiveCompiler.Frames
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open SchurSlice (W)
open SmallCycleControl (bits)
open FourierCode (fields)
open NandCompiler (ket)
variable {n m k : ℕ} {p : Fin k → Fin 4 → Fin k} {v : ℕ → Bool}

def data (n i : ℕ) :=
  if i < n*4+1 then zeroHigh (W n) (bits n) (wordAt 0 (bits n) i)
  else fixedWord (W n) 0
def taps (n m : ℕ) := interleave (bits m) (data n)

theorem safe (n m : ℕ) : Accepts (W n+2) (W m) (taps n m) := by
  apply interleave_safe (k:=m*4+1)
  intro i _
  unfold data
  split
  · rename_i hi
    have e : Accepts (W n) (bits n) (wordAt 0 (bits n) i) :=
      fun j hj => (wordAt_before 0 (n*4+1) (bits n) i hi j hj).trans_le
        (by rw [Nat.zero_add]; exact le_rfl)
    exact zeroHigh_safe (by omega) (e.weaken (by omega)) _
  · exact fixedWord_safe _ _ _

theorem read (hn : k ≤ n) (hx : AtBits v 0 (records hn p)) (hz : FixedPair v (W n))
    (i : Fin (n*4+1)) (m : ℕ) :
    Encodes v (bits m) (data n i.val) (fields (recordFrame hn p) i).val := by
  rw [data,if_pos i.isLt]
  have hk : (fields (recordFrame hn p) i).val < 2^bits n :=
    (fields (recordFrame hn p) i).isLt.trans_le (Nat.le_pow_clog (by decide) _)
  apply zeroHigh_nat hk hz
  intro j hj
  have h := (hx (finProdFinEquiv (i,⟨j,hj⟩))).trans (record_bit hn p i ⟨j,hj⟩)
  change v (0+(j+bits n*i.val)) = _ at h
  rw [Nat.add_comm j,← Nat.add_assoc] at h
  exact h

theorem send (hn : k ≤ n) (hm : k ≤ m) (p : Fin k → Fin 4 → Fin k) :
    (tapRule (safe n m)).Maps (records hn p) (records hm p) := by
  intro v hx hr
  have hz := firstPair_run hr
  refine records_read (v:=v) (A:=data n) (h:=hm) (p:=p) ?_
  intro a
  cases a using Fin.cases with
  | zero => exact read hn hx hz 0 m
  | succ a =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin m × Fin 4 ≃ Fin _).surjective a
    by_cases hi : i.val<n
    · let l : Fin n := ⟨i.val,hi⟩
      have e := read hn hx hz (finProdFinEquiv (l,j)).succ m
      by_cases hj : i.val < k
      · rw [FourierCode.record (recordFrame hn p) l j hj] at e
        rw [FourierCode.record (recordFrame hm p) i j hj]
        exact e
      · rw [FourierCode.padding (recordFrame hn p) l j (le_of_not_gt hj)] at e
        rw [FourierCode.padding (recordFrame hm p) i j (le_of_not_gt hj)]
        exact e
    · rw [FourierCode.padding (recordFrame hm p) i j (show k ≤ i.val by omega),data,
        if_neg (show ¬ (finProdFinEquiv (i,j)).succ.val < n*4+1 from by
          change ¬ j.val+4*i.val+1<n*4+1
          omega)]
      exact fixedWord_run hz 0 _

def room (n m : ℕ) := W n+W m+2+1
theorem source (n m : ℕ) : W n ≤ room n m := by unfold room; omega
theorem target (n m : ℕ) : W m ≤ room n m := by unfold room; omega
theorem pos (hn : 1≤n) : 0<W n :=
  Nat.mul_pos (Nat.succ_pos _) (digits_pos hn)

def circuit (hn : 1 ≤ n) (hm : 1 ≤ m) : Circuit (room n m) :=
  wireBridge (tapRule (safe n m)) (tapRule (safe m n)) (pos hn) (pos hm)
    (Nat.lt_succ_self _)
theorem action (hn : 1≤n) (hm : 1≤m) (a : k≤n) (b : k≤m) (p : Fin k → Fin 4 → Fin k) :
    run (circuit hn hm) (ReachPad (source n m) (ket (records a p))) =
      ReachPad (target n m) (ket (records b p)) :=
  wireBridge_run _ _ _ _ _ (send a b p) (send b a p)
theorem cost (hn : 1≤n) (hm : 1≤m) :
    (circuit hn hm).length ≤ 48+W n+2*W m :=
  (wireBridge_fee (tapRule (safe n m)) (tapRule (safe m n)) (pos hn) (pos hm)
    (Nat.lt_succ_self _)).2

section
variable {N M : ℕ → ℕ}
theorem taps_fast (hn : Fast N) (hm : Fast M) : TableBits (fun q => taps (N q) (M q)) := by
  have h := recordSize_fast.comp hn
  have w := bits_small.binary.comp hn
  apply interleave_fast (bits_small.binary.comp hm)
  intro i hi j hj
  simp only [data,ite_apply]
  exact A2TM.choose (p:=fun q => i q < N q*4+1)
    (nat_lt.comp (hi.pair (nplus (nprod hn (fast_const 4)) (fast_const 1))))
    (zeroHigh_fast h w (wordAt_fast (fast_const 0) w hi) hj)
    (fixedWord_fast h (fast_const 0) hj)
theorem room_fast (hn : Fast N) (hm : Fast M) : Fast (fun q => room (N q) (M q)) :=
  nplus (nplus (nplus (recordSize_fast.comp hn) (recordSize_fast.comp hm)) (fast_const 2))
    (fast_const 1)
theorem print (hn : Fast N) (hm : Fast M) (h : ∀ q, 1≤N q) (g : ∀ q, 1≤M q) :
    Uniform parameters (fun q => room (N q) (M q)) (fun q => circuit (h q) (g q)) := by
  have f := TMPair.unpair.fst
  exact wireBridge_print (recordSize_fast.comp hn) (recordSize_fast.comp hm)
    (fast_const 2) (room_fast hn hm)
    (tapRule_print (fun q => safe (N q) (M q)) (taps_fast (hn.comp f) (hm.comp f)))
    (tapRule_print (fun q => safe (M q) (N q)) (taps_fast (hm.comp f) (hn.comp f)))
    (fun q => pos (h q)) (fun q => pos (g q)) (fun _ => Nat.lt_succ_self _)
end
end FourierSchur.RecursiveCompiler.Frames

end
end

-- Recursive Compiler Columns
section

/-! A comparison on every position masks the rank scan on inactive
coordinates. The padded Fourier packet stores a zero in every such cell. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM OriginalAlphabet
open HeckeEncoding (Labels)
open RowExtensionPrinter (span choose_safe choose_run choose_fast)
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrint.Split (chooseDigit)
open BitCircuit (code)
open Tableaux (col)
variable {M d k n a : ℕ} {v : ℕ → Bool}

def gate (n M i : ℕ) := n+2+fee M+countPair (bits M)*i
def masked (n M i : ℕ) := pairResult (gate n M i) (bits M)
def line (n a M i : ℕ) := chooseDigit (gate n M i) (bits M) (fixedWord n i)
  id (result (n+2) a M i) (fixedWord n 0)
def scan (n a M : ℕ) := concatAt 2 firstPair
  (concatAt (fee M) (list (n+2) a M) (tile (countPair (bits M)) (line n a M)))
def count (M : ℕ) := 2+(fee M+countPair (bits M)*M)

theorem scan_safe (h : a+span M (M+1)≤n) : Live n (count M) (scan n a M) := by
  have h' : a+span M (M+1)≤n+2 := h.trans (Nat.le_add_right _ _)
  apply concat_safe (firstPair_safe _)
  apply concat_safe (safe h')
  apply tile_safe
  intro i hi
  have f : n+2 ≤ gate n M i := by unfold gate; omega
  exact choose_safe ((fixedWord_safe n i _).weaken f)
    ((seq_safe _).weaken (by unfold span at h; omega))
    (((before h') _ hi).weaken (Nat.le_add_right _ _)) ((fixedWord_safe n 0 _).weaken f)

theorem scan_before (n M : ℕ) : Available (n+count M) M (bits M) (masked n M) := by
  intro i hi
  apply (pair_before (gate n M i) (bits M)).weaken
  unfold gate count
  rw [Nat.add_assoc (n+2+fee M),← Nat.mul_succ,← Nat.add_assoc n 2,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem scan_read (hk : k≤M) (p : Labels k d) (b : Bool) (hx : AtBits v a (entry hk p b))
    (hc : AtBits v 0 (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))))
    (h : Runs n (count M) (scan n a M) v) (i : Fin M) :
    Encodes v (bits M) (masked n M i.val)
      (if hi : i.val < k then (col ((PathMarginals.turn b p).2.1.val.symm ⟨i.val,hi⟩)).val
        else 0) := by
  obtain ⟨hz,h⟩ := concat_run h
  obtain ⟨ht,h⟩ := concat_run h
  have f := firstPair_run hz
  have hw : M < 2^bits M := Nat.le_pow_clog (by decide) _
  have u := choose_run (fixedWord_run f i.val (bits M))
    ((reads_word (fin_numbered (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1)))).mp (reads_seq hc))
    (read hk p b hx ht i) (fixedWord_run f 0 (bits M)) (lt_trans i.isLt hw)
    (lt_of_le_of_lt hk hw) (tile_run h i.val i.isLt)
  by_cases hi : i.val<k
  · rw [dif_pos hi]
    rw [if_pos hi] at u
    exact (visit hk p b ⟨i.val,hi⟩) ▸ u
  · rw [dif_neg hi]
    rw [if_neg hi] at u
    exact u

section
variable {N A L I : ℕ → ℕ}

theorem pos_fast (a : Fast A) (m : Fast L) :
    BinaryBank (fun q => pos (A q) (L q)) := by
  intro i hi
  exact wordAt_fast (nplus a (bits_fast m)) (bits_fast m) hi

theorem fee_fast (m : Fast L) : Fast (fun q => fee (L q)) :=
  RankScan.fee_fast m (bits_fast m)

theorem count_fast (m : Fast L) : Fast (fun q => count (L q)) :=
  nplus (fast_const 2) (nplus (fee_fast m) (nprod (countPair_fast (bits_fast m)) m))

theorem gate_fast (n : Fast N) (m : Fast L) (i : Fast I) :
    Fast (fun q => gate (N q) (L q) (I q)) :=
  nplus (nplus (nplus n (fast_const 2)) (fee_fast m)) (nprod (countPair_fast (bits_fast m)) i)

theorem masked_fast (n : Fast N) (m : Fast L) :
    BinaryBank (fun q => masked (N q) (L q)) := by
  intro i hi
  exact pairResult_fast (gate_fast n m hi) (bits_fast m)

theorem scan_fast (n : Fast N) (a : Fast A) (m : Fast L) :
    TableRows (fun q => scan (N q) (A q) (L q)) := by
  have n' := nplus n (fast_const 2)
  have w := bits_fast m
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply concat_fast (fee_fast m) (RankScan.tape_fast n' m w (pos_fast a m)) _ hj
  intro k hk
  apply tile_fast (countPair_fast w) hk
  intro x y hx hy
  exact choose_fast (gate_fast n m hx) w (fixedWord_fast n hx)
    (B:=fun _ => id) (fun {_} h => h) (RankScan.ports_fast n' m w (pos_fast a m) hx) (fixedWord_fast n (fast_const 0)) hy
end
end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Hodge
section

/-! Use the coherent Hodge circuit and all three marked Fourier invocations
on arbitrary capacity-M input labels. The word order and the frame size are
part of the bill. The inverse certificate refers to the same gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Hodge
open Model NandCompiler RectShift QueryPhysical
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (pairSize output order)
open RowRecursionBoundary (fit columns price path)
open RowRecursionLedger (Fourier triple)
open CutWidthProjection (Inputs)
open AppendPort (label)
open SchurSlice (W)
open RowHalvingScale (TracedMove)
variable {M d v n : ℕ} {g δ : ℝ} {lib : Library} {l : List ℕ}

def input (q : Inputs M d v) := ket (RectEncoder.input (label q))
def shift (M d v : ℕ) := 48+W M+2*W (d*v)
def base (M d v : ℕ) (G : ℝ) :=
  ((shift M d v : ℝ) + G) +
    (price M (d*v) d : ℝ) + (Supplier.fee M d : ℝ)

def cost (M d v : ℕ) (g δ : ℝ) :=
  base M d v (3*g + ↑(RectEncoder.fee (d*v) d v δ))

theorem fit_frame (hm : 1≤M) (hv : 1≤d*v) (q : Inputs M d v) :
    run (Frames.circuit hm hv) (ReachPad (Frames.source M (d*v)) (input q)) =
      ReachPad (Frames.target M (d*v)) (ket (path q)) :=
  Frames.action hm hv (Nat.le_of_lt_succ q.1.isLt)
    (Nat.le_of_lt_succ (fit q).1.isLt) (FourierCode.coords (label q).val.2)

theorem prepare (hm : 1≤M) (hv : 1≤d*v) :
    Move (input (M:=M) (d:=d) (v:=v)) (fun q => ket (path q)) (shift M d v) 0 := by
  refine exact_move ⟨_,Frames.source M (d*v),Frames.target M (d*v),?_,?_,
    Frames.circuit hm hv,Frames.cost hm hv,?_⟩
  · unfold shift Frames.room
    omega
  · unfold shift Frames.room
    omega
  · exact fit_frame hm hv

theorem ordered (hm : 1≤M) (hd : 1≤d) (v : ℕ) :
    Move (RectEncoder.output (N:=M) (v:=v) hd) (output hd) (Supplier.fee M d) 0 := by
  have h : 0 < pairSize M d := RowHalvingPrint.pair_pos hm d
  have f := Supplier.permute (order M d).symm (h.trans_eq (InteractionLayerNext.Order.pairSize_eq M d))
    h (RectEncoder.output (v:=v) hd)
  simp only [InteractionLayerNext.Order.output_eq] at f
  exact f

theorem attached (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (h : TracedMove lib (fun q : RectEncoder.Label (d*v) d v => ket (RectEncoder.input q))
      (RectEncoder.output (by omega)) g δ l) :
    TracedMove lib (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (output (by omega)) (base M d v g) δ l := by
  have s := TracedMove.local_gates lib (prepare hm (show 1≤d*v from
    Nat.mul_pos (by omega) hv))
  have e := h.reindex
    (fun q : Inputs M d v => label (fit q))
  have a := TracedMove.local_gates lib (columns M v (by omega : 1≤d) 1).symm
  have b := TracedMove.local_gates lib (ordered hm (by omega : 1≤d) v)
  have y := (((s.trans e).trans a).trans (b.reindex label)).reindex RecursionNodeResize.asInput
  simp only [zero_add,add_zero,List.nil_append,List.append_nil] at y
  exact y

theorem traced (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hδ : 0<δ) (hδ' : δ ≤ 1/2)
    (f : Fourier lib (d*v) v g (δ/8) l) :
    TracedMove lib (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (output (by omega)) (cost M d v g δ) δ (triple l) :=
  attached hm hd hv (RowRecursionLedger.rect_raw rfl hd hv hδ hδ' f)

structure Device (lib : Library) (E : Σ n, Circuit n) (M d v : ℕ) (hd : 1≤d)
    (B δ : ℝ) (l : List ℕ) : Prop where
  enc : Enc E M d v hd δ
  inverse : PortAction (dagger E.2) (InteractionLayerNext.Order.column hd 1)
    (input (M:=M) (v:=v)) δ
  tickets : ∃ k : ℕ, (k:ℝ) ≤ B ∧ Billed (Extended lib) E.2 k l ∧
    Billed (Extended lib) (dagger E.2) k l.reverse

theorem device {B : ℝ} (hd : 1≤d)
    (h : TracedMove lib (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (output hd) B δ l) :
    ∃ E, Device lib E M d v hd B δ l := by
  obtain ⟨N,hx,hy,c,k,hk,hb,hc⟩ := h.circuit
  have a : Enc ⟨N,c⟩ M d v hd δ := ⟨hx,hy,fun _ _ f z => ⟨h.iso f z,hc f z⟩⟩
  exact ⟨⟨N,c⟩,a,a.decode,k,hk,hb,hb.dagger⟩

theorem actual (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hδ : 0<δ) (hδ' : δ ≤ 1/2)
    (f : Fourier lib (d*v) v g (δ/8) l) :
    ∃ E, Device lib E M d v (by omega) (cost M d v g δ) δ (triple l) :=
  device _ (traced hm hd hv hδ hδ' f)

theorem polynomial (B : ℝ) (hB : 0≤B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1≤A →
    ∀ {lib : Library} {l : List ℕ} {M d v w : ℕ} {L g : ℝ}, 1≤M → 2≤d → 1≤v → v≤w →
    1≤L → A≤L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    Fourier lib (d*v) w g (Real.exp (-(A*L))/80) l →
    ∀ hd : 1≤d, ∃ E, Device lib E M d v hd
      (base M d v (3*g+C*(d*v:ℕ)*L^c)) (Real.exp (-(A*L))) (triple l) := by
  obtain ⟨C,c,h⟩ := RowRecursionLedger.rectangle_uniform B hB
  refine ⟨C,c,?_⟩
  intro A ha lib l M d v w L g hm hd hv hvw hl hh hN f hp
  exact device hp (attached hm hd hv (h ha rfl hd hv hl hh hN (f.restrict hvw)))

end FourierSchur.RecursiveCompiler.Direct.Hodge

end
end

-- Recursive Compiler Mark
section

/-! In terminal insertion the zero marks remain zero. Every positive
retained mark changes from d+i+1 to d+h+i+1, with the same clock. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6200
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Mark
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrint.Split (digitWidth)
open RowRecursionSplit (marks)
open AppendRoute (Reg digit_val)
open AlphabetMask (Mask)
open NandCompiler (ket)
variable {M r d c h m : ℕ}

def add (M c d : ℕ) :=
  rule M (2*M+1) (2*M+1) le_rfl true 0 (shift (digitWidth M) c d)
    (shift (digitWidth M) 0 0)

theorem add_marks (k : Fin (M+1)) (a : Mask k.val r m) (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    (add M c d).Maps (packet k (marks M d a)) (packet k (marks M c a)) := by
  have hw : 2*M < 2^digitWidth M := Nat.le_pow_clog (by decide) _
  apply rule_run le_rfl le_rfl (Nat.zero_le _)
  · intro i hi
    simp only [marks,dif_pos hi,branch,if_true]
    cases e : a.val ⟨i.val,hi⟩ with
    | inl x =>
      simp only [Sum.elim_inl,digit_val (show d+x.val+1 ≤ 2*M by omega),
        digit_val (show c+x.val+1 ≤ 2*M by omega),if_pos (Nat.succ_pos _)]
      exact shifted (by omega) (by omega)
    | inr x =>
      simp only [Sum.elim_inr,Fin.val_zero,lt_self_iff_false,if_false]
      exact shifted (by omega) rfl
  · intro i hi
    simp only [marks,dif_neg hi.not_gt,Fin.val_zero]

def bank (M : ℕ) := space M (2*M+1)
def wire (hm : 1 ≤ M) (d c : ℕ) : Circuit (bank M) :=
  wireBridge (add M c d) (add M d c) (positive hm _) (positive hm _) (Nat.lt_succ_self _)
theorem wire_cost (hm : 1 ≤ M) (d c : ℕ) : (wire hm d c).length ≤ cost M (2*M+1) :=
  (wireBridge_fee (add M c d) (add M d c) (positive hm _) (positive hm _)
    (Nat.lt_succ_self _)).2

theorem fits (M : ℕ) : span M (2*M+1) ≤ bank M := first _ _
theorem run_wire (hm : 1 ≤ M) (k : Fin (M+1)) (a : Mask k.val r m)
    (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (wire hm d c) (ReachPad (fits M) (ket (packet k (marks M d a)))) =
      ReachPad (fits M) (ket (packet k (marks M c a))) :=
  wireBridge_run (positive hm _) (positive hm _) (Nat.lt_succ_self _) (fits M) (fits M)
    (add_marks k a hd hc) (add_marks k a hc hd)

section
variable {L D C : ℕ → ℕ}
theorem bank_fast (hl : Fast L) : Fast (fun q => bank (L q)) :=
  space_fast hl (wide_fast hl)
theorem wire_print (hl : Fast L) (hd : Fast D) (hc : Fast C) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => bank (L q)) (fun q => wire (hm q) (D q) (C q)) := by
  have hz := fast_const (α:=ℕ) (0:ℕ)
  have hw := wide_fast hl
  exact wireBridge_print (span_fast hl hw) (span_fast hl hw)
    (amount_fast hl) (bank_fast hl)
    (rule_print hl hw hw true hz (shift_fast hl hc hd)
      (shift_fast hl hz hz) (fun _ => le_rfl))
    (rule_print hl hw hw true hz (shift_fast hl hd hc)
      (shift_fast hl hz hz) (fun _ => le_rfl))
    (fun q => positive (hm q) _) (fun q => positive (hm q) _) (fun _ => Nat.lt_succ_self _)
end
end FourierSchur.RecursiveCompiler.Mark

end
end

-- Recursive Compiler Insert
section

/-! Stable insertion of both streams on their original clocks.
The same printed gate list separates lower path records from the
original tableaux and restores these records in the residual paths. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Stream
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open NandCompiler (ket join zeros)
open AppendRoute (Reg Aligned digit digit_val stream sparse path)
open SchurControl (carry)
open InteractionLayerNext (Printed)
variable {M n m k u w t r c d : ℕ} {x y z x' y' z' : Reg M}

abbrev size (M w : ℕ) := w+Split.room M
theorem a (w M : ℕ) : w+0+Split.span M ≤ size M w := Nat.add_le_add_left (Split.left M) _
theorem b (w M : ℕ) : w+Split.span M+Split.span M ≤ size M w := by
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Split.right M) _
def room (M u w m : ℕ) := RowExtensionPrinter.Layout.room u w m (Split.span M) (u+w) (size M w)
def full (M u w : ℕ) := max (room M u w 0) (room M u w (Split.span M))
def space (M u w m : ℕ) := RowExtensionPrinter.Layout.compact u w m (Split.span M)
def work (M u w : ℕ) := RowExtensionPrinter.Layout.work (u+w) (size M w)

theorem left (M u w : ℕ) : space M u w 0 ≤ full M u w :=
  (RowExtensionPrinter.Layout.after _ _ _ _ _ _).trans (le_max_left _ _)
theorem right (M u w : ℕ) : space M u w (Split.span M) ≤ full M u w :=
  (RowExtensionPrinter.Layout.after _ _ _ _ _ _).trans (le_max_right _ _)
theorem temp (M u w : ℕ) : work M u w ≤ full M u w :=
  (RowExtensionPrinter.Layout.before _ _ 0 _ _ _).trans (le_max_left _ _)

def openPair (hw : 0<w) (u M : ℕ) : Circuit (room M u w 0) :=
  RowExtensionPrinter.Layout.circuit hw (show u+w ≤ u+w from le_rfl) (a w M)
def closePair (hw : 0<w) (u M : ℕ) : Circuit (room M u w (Split.span M)) :=
  RowExtensionPrinter.Layout.circuit hw (show u+w ≤ u+w from le_rfl) (b w M)
def double (hm : 1≤M) (u w t : ℕ) : Circuit (work M u w) :=
  together [] (together (carry w (Split.gates hm t)) (carry w (Split.gates hm t)))
def split (hm : 1≤M) (hw : 0<w) (u t : ℕ) : Circuit (full M u w) :=
  widen (le_max_left _ _) (dagger (openPair hw u M)) ++
    widen (temp M u w) (double hm u w t) ++ widen (le_max_right _ _) (closePair hw u M)

def fromPair (p : Bits u) (q : Bits w) (z z' : Reg M) :=
  RowExtensionPrinter.Layout.ports p q (zeros 0) (zeros 0) (Split.word z) (Split.word z')
def toPair (p : Bits u) (q : Bits w) (x x' y y' : Reg M) :=
  RowExtensionPrinter.Layout.ports p q (Split.word x) (Split.word x') (Split.word y) (Split.word y')
def init (p : Bits u) (q : Bits w) (z z' : Reg M) :=
  RowExtensionPrinter.Layout.banks (show u+w ≤ u+w from le_rfl) (a w M) p q
    (zeros 0) (zeros 0) (Split.word z) (Split.word z')
def donePair (p : Bits u) (q : Bits w) (x x' y y' : Reg M) :=
  RowExtensionPrinter.Layout.banks (show u+w ≤ u+w from le_rfl) (b w M) p q
    (Split.word x) (Split.word x') (Split.word y) (Split.word y')

theorem widen_id (g : Circuit n) (v : Space n) : run (widen le_rfl g) v = run g v := by
  have e := widen_run (le_refl n) g v
  rw [ReachPad_self,ReachPad_self] at e
  exact e

theorem one (hm : 1≤M) (q : Bits w) (ht : t ≤ 2*M) (h : Aligned (digit M t) y x z) :
    run (carry w (Split.gates hm t)) (ket (padBits (a w M) (join (join q (zeros 0)) (Split.word z)))) =
      ket (padBits (b w M) (join (join q (Split.word x)) (Split.word y))) := by
  have hh := Split.aligned_run hm h
  rw [digit_val ht] at hh
  have e := carryWiden_run (Split.gates hm t) (le_refl (w+Split.room M))
    (Split.word z) (join (Split.word x) (Split.word y)) q (Split.left M) (Split.right M) hh
  have hq : join q (zeros 0) = q := by
    funext i
    exact NandCompiler.join_left _ _ i
  change run (carry w (Split.gates hm t))
    (basisPad (w+Split.room M) (join (join q (zeros 0)) (Split.word z))) =
    basisPad (w+Split.room M) (join (join q (Split.word x)) (Split.word y))
  rw [hq,basisPad_assoc]
  rw [widen_id] at e
  exact e

theorem triple {A B C n' m' : ℕ} (hl : n'≤A) (hi : B≤A) (hj : B≤C) (hr : m'≤C)
    (u : Circuit A) (v : Circuit B) (w : Circuit C) (p : Space n') (x y : Space B) (q : Space m')
    (hu : run (dagger u) (ReachPad hl p) = ReachPad hi x)
    (hv : run v x = y)
    (hw : run w (ReachPad hj y) = ReachPad hr q) :
    run (widen (le_max_left A C) (dagger u) ++
      widen (hi.trans (le_max_left A C)) v ++ widen (le_max_right A C) w)
      (ReachPad (hl.trans (le_max_left A C)) p) =
      ReachPad (hr.trans (le_max_right A C)) q :=
  RowExtensionPrinter.Stage.chain_run (RowExtensionPrinter.Stage.chain_run
    (RowExtensionPrinter.Stage.enlarge (le_max_left A C) hu)
    (RowExtensionPrinter.Stage.expand_run (hi.trans (le_max_left A C)) hv))
    (RowExtensionPrinter.Stage.enlarge (le_max_right A C) hw)

theorem action (hm : 1≤M) (hw : 0<w) (p : Bits u) (q : Bits w)
    (ht : t ≤ 2*M) (h : Aligned (digit M t) y x z) (h' : Aligned (digit M t) y' x' z') :
    run (split hm hw u t) (ReachPad (left M u w) (ket (fromPair p q z z'))) =
      ReachPad (right M u w) (ket (toPair p q x x' y y')) := by
  have s := RowExtensionPrinter.Layout.run_layout hw (show u+w ≤ u+w from le_rfl)
    (a w M) p q (zeros 0) (zeros 0) (Split.word z) (Split.word z')
  have e : run (dagger (openPair hw u M))
      (ReachPad (RowExtensionPrinter.Layout.after u w 0 (Split.span M) (u+w) (size M w)) (ket (fromPair p q z z'))) =
      ReachPad (RowExtensionPrinter.Layout.before u w 0 (Split.span M) (u+w) (size M w)) (ket (init p q z z')) := by
    rw [run_dagger]
    exact (run _).symm_apply_eq.mpr s.symm
  have g : run (double hm u w t) (ket (init p q z z')) = ket (donePair p q x x' y y') :=
    together_run (c:=[]) (by rfl) (together_run (one hm q ht h) (one hm q ht h'))
  have f := RowExtensionPrinter.Layout.run_layout hw (show u+w ≤ u+w from le_rfl)
    (b w M) p q (Split.word x) (Split.word x') (Split.word y) (Split.word y')
  exact triple (RowExtensionPrinter.Layout.after u w 0 (Split.span M) (u+w) (size M w))
    (RowExtensionPrinter.Layout.before u w 0 (Split.span M) (u+w) (size M w))
    (RowExtensionPrinter.Layout.before u w (Split.span M) (Split.span M) (u+w) (size M w))
    (RowExtensionPrinter.Layout.after u w (Split.span M) (Split.span M) (u+w) (size M w))
    (openPair hw u M) (double hm u w t) (closePair hw u M)
    (ket (fromPair p q z z')) (ket (init p q z z')) (ket (donePair p q x x' y y'))
    (ket (toPair p q x x' y y')) e g f

theorem insert {P : HeckeEncoding.Labels k (r+c)} {A : HeckeEncoding.Labels m (r+d)}
    {Y : HeckeSplit.Residual k r c} {Z : HeckeSplit.Residual m r d}
    (hm : 1≤M) (hw : 0<w) (p : Bits u) (q : Bits w)
    (hk : k≤M) (hd : d≤c) (hc : r+c≤2*M) (h : CutInsert.Recorded P Y A Z) :
    run (dagger (split hm hw u (r+d)))
      (ReachPad (right M u w) (ket (toPair p q (sparse M (r+d) P false)
        (sparse M (r+d) P true) (stream M Z false) (stream M Z true)))) =
      ReachPad (left M u w) (ket (fromPair p q (stream M Y false) (stream M Y true))) := by
  rw [run_dagger]
  exact (run _).symm_apply_eq.mpr (action hm hw p q (by omega : r+d≤2*M)
    (AppendRoute.aligned h hk hd hc false) (AppendRoute.aligned h hk hd hc true)).symm

theorem separate {P : HeckeEncoding.Labels k c} {A : HeckeEncoding.Labels m d}
    {e : Bool → Fin m → Fin k} (hm : 1≤M) (hw : 0<w) (p : Bits u) (q : Bits w)
    (hk : k≤M) (hd : d≤c) (hc : c≤2*M) (h : CutInsert.Upper P A e) :
    run (split hm hw u d) (ReachPad (left M u w) (ket (fromPair p q (path M P false) (path M P true)))) =
      ReachPad (right M u w) (ket (toPair p q (sparse M d P false)
        (sparse M d P true) (path M A false) (path M A true))) :=
  action hm hw p q (by omega) (AppendRoute.aligned_rows h hk hd hc false)
    (AppendRoute.aligned_rows h hk hd hc true)

end FourierSchur.RecursiveCompiler.Stream

end
end
