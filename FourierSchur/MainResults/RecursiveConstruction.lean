import FourierSchur.CircuitAssembly.Ticket
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.Workspace.Core
import FourierSchur.Recursion.TapePrice
import FourierSchur.ExteriorPowers.ExteriorTintOperationPrint
import FourierSchur.Recursion.BranchOut
import FourierSchur.Recursion.MarketByCapInduct
import FourierSchur.Recursion.MarketNode

-- Main Install Recursive
section

/-! Replace the four children by a generated narrow family. The only
bounds imposed on that family refer to its own size and precision.
All parent address bounds and polynomial changes are derived here. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.MainInstall.Recursive
open Model Model.Generation EffectiveLibraryBits OriginalAlphabet
open PulseSlot.Variable.Physical.Digit.Unified (Published poolWith growthRate)
open SmallUniform (pvParameter pvOpen)
open SchurSlice (W)
open FourierSchur.Uniform (params)
open MainTensor (narrowAt Shears target_large child_range)
open ClockLift.Request (capacity)
open Tensor (quota radius)
open Ticket (spacing Tariff rescale)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {P Q : Polynomial ℕ} {S : ℕ → ℕ} {p τ A a X : ℝ} {m w : ℕ}

structure Narrow (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (P : Polynomial ℕ) : Prop where
  width : Fast (fun y => B (pvOpen y))
  prints : Uniform params (fun x => W x.1+B x) U
  valid : ∀ i q : ℕ, 2 ≤ i → 10 ≤ q → narrowAt i (U (i,i,q)) (1/(q:ℝ))
  tape : ∀ i q : ℕ, 2 ≤ i → 10 ≤ q → B (i,i,q) ≤ i*P.eval (Nat.clog 2 (2*i*q))

theorem low (S : ℕ → ℕ) (z d : ℕ) : 10 ≤ 3*quota S z d := by
  have h : 10 ≤ quota S z d := target_large _ _ _
  omega

theorem Narrow.requests (h : Narrow U P) (S : ℕ → ℕ) : Requests U S :=
  fun z d i hi => h.valid i _ (child_range hi).1 (low S z d)

theorem Narrow.fit (h : Narrow U P) (S : ℕ → ℕ) :
    ∀ z d i, Called S z i → B (slot S z d i) ≤ (capacity z)^2*(rescale P).eval (radius z d) := by
  intro z d i hi
  exact Ticket.window (v:=d) (s:=S z) (le_max_right _ _) (le_max_left _ _) hi
    (h.tape i _ (child_range hi).1 (low S z d))

theorem Narrow.replace (h : Narrow U P) (F : Shears τ) (D : MainCount.Driver)
    (hF : F.Compact D) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Family.Provides F D U S A r a :=
  Family.next F D hF hs h.width h.prints (h.requests S) (h.fit S) hA r ha

theorem Narrow.step (h : Narrow U P) (F : Shears (2+p)) (D : MainCount.Driver)
    (hF : F.Compact D) (hq : Tariff F D 1 10 growthRate Q)
    (hm : 2 ≤ m) (hw : 1 ≤ w) (hx : 1 < X) :
    Family.Stage F D U Q m w X :=
  Family.stage (h.replace F D hF (S:=spacing m w X) (fast_const _) zero_le_one 10 le_rfl)
    hq hm hw hx

def Rate (p : ℝ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (Q : Polynomial ℕ) :=
  ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
    ((B (i,i,q) + (U (i,i,q)).length:ℕ):ℝ) ≤
      Recursion.weight p i i * ((Q.eval (Nat.clog 2 (2*i*q)):ℕ):ℝ)

theorem Rate.bound (hg : Rate p U Q) (hp : 0 < p) (hp' : p ≤ 1) (S : ℕ → ℕ) :
    ∀ z d, capacity z ≤ 2^d → ∀ i, Called S z i →
      B (slot S z d i) + (U (slot S z d i)).length ≤ (capacity z)^3*(rescale Q).eval d := by
  intro z d hd i hi
  have hm := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hd
  exact Ticket.window_cost (s:=S z) hp hp' hm le_rfl hi
    (hg i _ (child_range hi).1 (low S z d))

theorem Narrow.publish (h : Narrow U P) (hg : Rate p U Q)
    (hp : 0 < p) (hp' : p ≤ 1) (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D)
    (hτ : Rank.omega < τ) (ht : τ ≤ 3) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ T V G R, Published A r a V G R
      (poolWith (engine:=installed F D U hs h.width h.prints (h.requests S) T) A r a) :=
  supply F D U hs h.width h.prints (h.requests S) hτ ht hF (h.fit S) (hg.bound hp hp' S)
    hA r ha

end FourierSchur.MainInstall.Recursive

end
end

-- Main Install Exit
section

/-! Both charges and the clean action belong to one generated gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainInstall.Recursive
open Model EffectiveLibraryBits
open SmallUniform (pvOpen targetCost)
open FourierSchur.Uniform (Instance params)
open Recursion (weight)
open SchurSlice (W)

def Output (p : ℝ) : Prop :=
  ∃ (B : Instance → ℕ) (U : ∀ x : Instance, Circuit (W x.1+B x)) (P : Polynomial ℕ) (J c : ℝ),
    0 < J ∧ 0 < c ∧ Fast (fun y => B (pvOpen y)) ∧ Generation.Uniform params _ U ∧
    ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
      let x : Instance := (i,i,q)
      MainTensor.narrowAt i (U x) (1/(q:ℝ)) ∧ B x ≤ i * P.eval (Nat.clog 2 (2*i*q)) ∧
      ((U x).length:ℝ) ≤ targetCost (weight p) J c x

theorem Output.finish {p : ℝ} (h : Output p) (hp : 0 < p) :
    ∃ (B : Instance → ℕ) (U : ∀ x : Instance, Circuit (W x.1+B x)) (P Q : Polynomial ℕ),
      Narrow U P ∧ Rate p U Q := by
  obtain ⟨B,U,P,J,c,hJ,hc,hb,hu,h⟩ := h
  refine ⟨B,U,P,P+printFee J c,⟨hb,hu,?_,?_⟩,?_⟩
  · exact fun i q hi hq => (h i q hi hq).1
  · exact fun i q hi hq => (h i q hi hq).2.1
  · intro i q hi hq
    exact include_width P hp hJ hc hi hq (h i q hi hq).2.1 (h i q hi hq).2.2

end FourierSchur.MainInstall.Recursive

end
end

-- Recursive Compiler Tensor Four
section

/-! Each of the four slot calls costs its printed width in either direction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open MainTensor.Live (Active liveCost billed_active)
open TransformReduction (Machine)
open InteractionLayerNext (chain Trace)
open InteractionLayerNext.Rows (directed)
open RowEncoding (Lock)
variable {T V : Machine} {J J' K K' n m : ℕ} {x y : Cell} {c f : Circuit n}
open InteractionLayerNext.Rows (execute)

def cellLine (T : Machine) (B : ℕ) (c : Cell) := c.1 ≤ B ∧ Cost T c.2 B

def four (T : Machine) (B z : ℕ) :=
  cellLine T B (execute T 0 z) ∧ cellLine T B (execute T 1 z) ∧
  cellLine T B (execute T 2 z) ∧ cellLine T B (execute T 3 z)

theorem line_of_execute (i z : ℕ) (h : (execute T i z).1 ≤ K) : cellLine T K (execute T i z) :=
  ⟨h, (Cost.direction (x:=T (InteractionLayerNext.Rows.index i z))
    (Cost.row T _) (InteractionLayerNext.Rows.inverse i)).relax h⟩

theorem narrow_four {lib : Library} {H : ℝ} {z : ℕ} (h : Ledger.four T lib K H z) : four T K z :=
  ⟨line_of_execute _ _ h.1.1,line_of_execute _ _ h.2.1.1,
    line_of_execute _ _ h.2.2.1.1,line_of_execute _ _ h.2.2.2.1⟩

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Pass
section

/-! Bounds for the register permutations around the ordered slots. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical RowExtensionPrinter
open InteractionLayerNext (chain chain_length)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
variable {M r d c v B L u s w N : ℕ} {lib : Library} {H : ℝ} {T : Machine}

open Ledger (routes tail_routes)

theorem tail_pay (hm : 1≤M) (hs : r+c≤2*M) {a b : Cell}
    (ha : cellLine T B a) (hb : cellLine T B b) :
    Cost T (Tail.suffix hm hs a b).2 (AppendRoute.fee M+2*B) := by
  let u := Tail.undo hm hs
  let v := Erase.gate (Stage.pairSize M) (RowHalvingPrint.pairBits M (r+c))
  have p := serial (x:=v) (y:=b) (Cost.gates T v.2) hb.2
  have q := serial (x:=u) (y:=chain v b) (Cost.gates T u.2) p
  have z := serial (x:=leave (Stage.header M) a) (y:=chain u (chain v b))
    (spectator (x:=a) ha.2 _) q
  have f : u.2.length + v.2.length ≤ AppendRoute.fee M := tail_routes hm hs
  exact z.relax (by omega)

theorem last_pair (x : Input L M u s w) (h : four T B (pack N L M u s w)) :
    Cost T (Tail.printer T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) := by
  rw [Tail.exact_job x T N]
  exact tail_pay _ _ h.2.2.1 h.2.2.2

theorem pass_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) {a b : Cell}
    (ha : cellLine T B a) (hb : cellLine T B b) :
    Cost T (pass hm hn v a b).2 (AppendRoute.fee M+2*B) := by
  let k := cutter hm d v
  let j := separator hm hn
  have p := serial (x:=leave (Stage.header M) b) (y:=k)
    (spectator (x:=b) hb.2 _) (Cost.gates T k.2)
  have q := serial (x:=j) (y:=chain (leave (Stage.header M) b) k) (Cost.gates T j.2) p
  have z := serial (x:=leave (Stage.pairSize M) a) (y:=chain j (chain (leave (Stage.header M) b) k))
    (spectator (x:=a) ha.2 _) q
  have f : j.2.length+k.2.length ≤ AppendRoute.fee M := routes hm hn hv
  exact z.relax (by omega)

theorem first_pair (x : Input L M u s w) (h : four T B (pack N L M u s w)) :
    Cost T (binaryPass T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) := by
  rw [pack_pass x T N]
  exact pass_pay _ _ (RowRecursionPrice.boundary_ok x).2.2 h.1 h.2.1

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Insert
section

/-! A single occupied row in a rectangular splitting step. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical
open InteractionLayerNext (chain chain_length)
open RowExtensionPrinter.Stage (header)
open Insertion (openFrame openChild pathBody link merge)
open RowRecursionPrice (Input width retained delta)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
variable {M n r d h c v J K j k L u s w N : ℕ} {lib : Library}
  {H : ℝ} {x E F : Cell} {T : Machine}

open Ledger (empty)

theorem frame (hm : 1≤M) (hn : 1≤n) (p : Cost T x.2 J) :
    Cost T (openFrame hm hn x).2 (J+(pathBody hm hn).2.length) := by
  have f := serial (x:=Insertion.undo x) (y:=pathBody hm hn)
    p.dagger (Cost.gates T (pathBody hm hn).2)
  exact spectator (x:=chain (Insertion.undo x) (pathBody hm hn)) f (header M)

theorem child (hm : 1≤M) (ha : 1≤RowRecursionChild.cap M c v) (p : Cost T x.2 J) :
    Cost T (openChild hm c v ha x).2
      ((Direct.shrink hm c v).2.length+(J+(pathBody hm ha).2.length)) := by
  have f := serial (x:=Direct.shrink hm c v) (y:=openFrame hm ha x)
    (Cost.gates T _) (frame (x:=x) hm ha p)
  exact f

theorem insertion (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (e : Cost T E.2 J) (f : Cost T F.2 j) :
    Cost T (link hm r d h v ha hb E F).2 (AppendRoute.fee M+J+j) := by
  have q := serial (x:=merge hm r d h) (y:=Insertion.undo (openChild hm (d+h) v ha E))
    (Cost.gates T _) (child (x:=E) hm ha e).dagger
  have z := serial (x:=openFrame hm hb F)
    (y:=chain (merge hm r d h) (Insertion.undo (openChild hm (d+h) v ha E))) (frame (x:=F) hm hb f) q
  have a := Insertion.link_bill hm hc ha hb hv r empty empty
  have b : (link hm r d h v ha hb empty empty).2.length ≤ AppendRoute.fee M := by
    have w : amount empty = 0 := rfl
    rw [w,zero_add,zero_add] at a
    exact (Nat.le_add_right _ _).trans a
  simp only [link,openChild,openFrame,Insertion.undo,chain_length,dagger_cost,leave_length,
    empty,List.length_nil] at b
  exact z.relax (by omega)

theorem linear (x : Input L M u s w) (p : four T J (pack N L M u s w))
    (E F : Machine) (e : Cost T (E (pack N L M u s w)).2 j)
    (f : Cost T (F (pack N L M u s w)).2 k ) :
    let z := pack N L M u s w
    Cost T (Insertion.program T E F z).2 (3*AppendRoute.fee M+4*J+j+k) := by
  intro z
  have m : Cost T (Insertion.work E F z).2 (AppendRoute.fee M+j+k) := by
    unfold z
    rw [Insertion.work_eq x]
    have hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
      (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
    exact insertion _ (by omega) _ _ (RowRecursionPrice.boundary_ok x).2.2 _ e f
  have q := serial (x:=Insertion.work E F z) (y:=Tail.printer T z) m (last_pair x p)
  have a := serial (x:=binaryPass T z) (y:=chain (Insertion.work E F z) (Tail.printer T z))
    (first_pair x p) q
  exact a.relax (by omega)

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Triple
section

/-! Charge each of the three recursive transforms in a rectangle by the labels it uses. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model SmallUniform A2TM
open EffectiveLibraryBits hiding pack
open InteractionLayerNext (Printed PortAction chain chain_action chain_printed)
open InteractionLayerNext.Rows (directed pack)
open RowRecursionPrice (Input width delta tolerance)
open TransformReduction (Machine)
open QueryPhysical (Library)
open RecursiveTransform.Front (ordinary ordinary_print ordinary_actual ordinary_fee)
open Direct (Enc)
open Direct.Explicit
open Direct.Explicit.Lane
open RectRegisters (Item)
open NandCompiler (ket)
variable {L M N m n w v r d s u K J : ℕ} {A H : ℝ} {lib : Library}
variable {E F : Box} {T V : Machine} {f g l y : ℕ → ℕ}

theorem bundle_paid (n d : ℕ) (p : Lane.Pieces) (S : Box)
    (u : Cost T S.2 J) :
    Cost T (Lane.bundle n d p S).2 (Lane.fixed p + 3*J) := by
  have a := spectator (x:=directed S true) (Cost.direction (x:=S) u true) (RectRegisters.W n)
  have b := spectator (x:=S) u (InteractionLayerNext.Order.wordSize n d)
  have c := spectator (x:=Lane.withWord n d S) b (RectRegisters.W n)
  have d' := Cost.direction (x:=Lane.withWord n d S) b true
  have l := serial (x:=p.init) (y:=Lane.unpack n S) (Cost.gates T _) a
  have t := serial (x:=chain p.init (Lane.unpack n S)) (y:=p.middle) l (Cost.gates T _)
  have h := serial (x:=leave (RectRegisters.W n) (Lane.withWord n d S)) (y:=p.swap)
    c (Cost.gates T _)
  have r := serial (x:=chain (leave (RectRegisters.W n) (Lane.withWord n d S)) p.swap)
    (y:=directed (Lane.withWord n d S) true) h d'
  have y := serial (x:=chain (chain p.init (Lane.unpack n S)) p.middle)
    (y:=Lane.finish n d S p.swap) t r
  exact y.relax (by unfold Lane.fixed;omega)

theorem entry_paid (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n)
    (p : Cost T F.2 J) :
    Cost T (Substitution.entry hn hd N F).2 (163000000*(4*6^4*n*(N+1)^5)+J) := by
  let a := ordinary hn hd (Lane.denominator N)
  have b := spectator (x:=F) p (Lane.keySize n d)
  have t := spectator (x:=leave (Lane.keySize n d) F) b (SchurVariable.u n)
  have q := serial (x:=a) (y:=Lane.useKey n d F) (Cost.gates T _) t
  have e := (ordinary_fee hn hd (Lane.denominator N)).trans (Nat.mul_le_mul_left _ (Lane.scale h hs))
  exact q.relax (Nat.add_le_add_right ((Nat.le_add_left _ _).trans e) _)

theorem cell_paid (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ)≤Real.exp N) (p : Cost T F.2 J) :
    Cost T (Substitution.cell hn hd v N F).2 (Lane.coefficient*n*(N+2)^5+3*J) := by
  apply (bundle_paid n d (Lane.pieces hn d v N) (Substitution.entry hn hd N F)
    (entry_paid (F:=F) hn hd h hs p)).relax
  have a := Lane.part_cost hn h hs hv
  have e : 4*6^4*n*(N+1)^5 ≤ 4*6^4*n*(N+1+1)^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  unfold Lane.coefficient
  rw [Nat.add_mul,Nat.add_mul]
  have t : 3*163000000*(4*6^4)*n*(N+2)^5 = 3*163000000*(4*6^4*n*(N+1+1)^5) := by ring
  rw [t]
  omega

open Substitution (Family)
variable {X : Family}

theorem full_bill (hd : 2≤d) (hv : 1≤v) (hx : d*v ≤ M) (hm : (M:ℝ)≤Real.exp N)
    (p : Cost T (X (d*v) v).2 J) :
    Cost T (Substitution.rectangle X N d v).2 (Lane.coefficient*M*(N+2)^5+3*J) := by
  rw [Substitution.full X hd hv]
  have a := Nat.le_mul_of_pos_right d hv
  have b := Nat.le_mul_of_pos_left v (by omega : 0<d)
  exact (cell_paid (F:=X (d*v) v) (hd.trans a) hd a b ((Nat.cast_le.mpr hx).trans hm) p).relax
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)) _)

theorem request_bill (x : Input L M r s w) (hm : (M:ℝ)≤Real.exp N)
    (p : Cost T (X (2*delta L r*width M r w) (width M r w)).2 J) :
    Cost T (Substitution.request X (pack N L M r s w)).2 (Lane.coefficient*M*(N+2)^5+3*J) := by
  rw [Substitution.at_pack]
  exact full_bill (by have := (RowRecursionPrice.cut_ok x).2.1;omega)
    (RowRecursionPrice.width_ok x).1 (RowRecursionPrice.boundary_ok x).2.2 hm p

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Upper
section

/-! Preparation for a split preserves the bound for the upper child. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open Branch (pair_charge path_charge adjust_charge prepare adjust upper pairPath)
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}

theorem charge_plain {C : Cell} (h : RecursiveCompiler.amount C ≤ J) : Cost T C.2 J :=
  (Cost.gates T C.2).relax ((Nat.le_add_right _ _).trans h)

theorem prepare_charge (hm : 1≤M) (hn : 1≤n) (hu : u≤2*M) (h : n≤M)
    (he : Cost T E.2 J) :
    Cost T (prepare hm hn u E).2 (402000*allowance M+J) := by
  have a := charge_plain (T:=T) (C:=pairPath hm u) (pair_charge hm u)
  have b := charge_plain (T:=T) (C:=Insertion.pathBody hm hn) (path_charge hm hn h)
  have c := charge_plain (T:=T) (C:=adjust hm n u) (adjust_charge hm hu h)
  have g := spectator (x:=chain (undo (Insertion.pathBody hm hn)) E)
    (serial (x:=undo (Insertion.pathBody hm hn)) (y:=E) b.dagger he) (pairSize M)
  have z := serial (x:=pairPath hm u) (y:=chain (upper hm hn E) (undo (adjust hm n u)))
    a (serial (x:=upper hm hn E) (y:=undo (adjust hm n u)) g c.dagger)
  exact z.relax (by omega)

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Common
section

/-! A common finite price on the union. It is used for installation only. Each gate is subsequently charged at its own dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 265000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical OriginalAlphabet
open TransformReduction (Machine)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open MainPhysical (joinBank)
open MainPhysical.Digital (row_printer row_program)
open MainInstall (Source)
variable [engine : Source] {V T : Machine} {G : Polynomial ℕ} {t e K N L M D : ℕ}

def stock := poolWith (engine:=engine) 1 10 growthRate

theorem finite_stock (N : ℕ) : ∃ R, Priced (joinBank (stock (engine:=engine)) N) R := by
  let B := ⌈Real.exp N⌉₊
  let I := Finset.range (B+1)
  let f := fun m d => finitePrice (e:=engine) 1 10 growthRate m d N
  refine ⟨∑ m ∈ I, ∑ d ∈ I, f m d,?_⟩
  rintro n b F ⟨m,d,_,_,hm,hd,h⟩
  have u : m ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.cast_le.mp (hm.trans (Nat.le_ceil _))))
  have v : d ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.cast_le.mp (hd.trans (Nat.le_ceil _))))
  have c := finite_price (e:=engine) (a:=growthRate) (A:=1) zero_le_one le_rfl 10 m d N n b F h
  refine c.trans (Nat.mul_le_mul_left _ ?_)
  have hv := Finset.single_le_sum (f:=f m) (fun i _ => Nat.zero_le _) v
  exact hv.trans (Finset.single_le_sum (f:=fun i => ∑ j ∈ I, f i j)
    (fun _ _ => Nat.zero_le _) u)

def stocked (V : Machine) (t K : ℕ) :=
  ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L →
    Substitution.Selective.InstalledAt V (stock (engine:=engine)) t L m

attribute [local irreducible] growthRate floorLevel QueryPulseThreshold.threshold Real.exp
theorem provisioned (l₀ : ℕ) (hp : Supplied (e:=engine) 1 10 growthRate V G) :
    ∃ T t K e, l₀ ≤ K ∧ row_program V T t K e ∧ stocked (engine:=engine) V t K := by
  obtain ⟨l,t,_,rates⟩ := polynomial_rates G G
  obtain ⟨T,J,e,ht,ho,hd,hl,hr,hsize⟩ :=
    row_printer (V:=V) hp.1 (show 40 ≤ max t 40 from le_max_right ..)
  let H := max (floorLevel 1 10 growthRate) (QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10)
  let K := max J (max (max l₀ l) H)
  refine ⟨T,max t 40,K,e,(le_max_left l₀ l).trans ((le_max_left _ H).trans (le_max_right J _)),⟨ht,?_,hd,?_,?_,hsize⟩,?_⟩
  · exact fun N hn => ho N ((le_max_left ..).trans hn)
  · exact fun N hn => hl N ((le_max_left ..).trans hn)
  · exact fun N hn => hr N ((le_max_left ..).trans hn)
  intro L m hL hK hm he d _ hd _ hv
  obtain ⟨_,hx⟩ := max_le_iff.mp hK
  obtain ⟨hx,hy⟩ := max_le_iff.mp hx
  obtain ⟨hf,hw⟩ := max_le_iff.mp hy
  obtain ⟨hN,hg,_⟩ := rates _ ((le_max_right l₀ l).trans hx)
  have hM : (m:ℝ) ≤ Real.exp (L^2:ℕ) :=
    he.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_self_pow (by decide) L)))
  have ha : Real.exp (L^2:ℕ) ≤ Real.exp (growthRate*(L^2:ℕ)) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg _) growth_one)
  have h := Supplied.installed (e:=engine) hp hw (M:=m) (D:=d) ⟨hf,hd,hv.trans ha,hM.trans ha⟩ hm
  obtain ⟨R,hR⟩ := finite_stock (engine:=engine) (L^2)
  exact ⟨G.eval _,R,_,hg.trans (Nat.pow_le_pow_right hN (le_max_left _ _)),
    MainPhysical.joined (lib':=joinBank (stock (engine:=engine)) (L^2)) h (fun _ _ _ hc => ⟨m,d,hm,hd,hM,hv,hc⟩) hR⟩

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Fork
section

/-! Account for the upper, lower and three rectangular child calls. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family request lower fork fork_eq calls)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

variable {Y₀ : Family}

/-- The second family records the wire budget as a length for the existing
    occurrence sums. No gates from it are inserted into the implementation. -/
def Costs (T : Machine) (X Y : Family) :=
  ∀ n w : ℕ, Cost T (X n w).2 (Y n w).2.length

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.four T lib b₀ H (pack N L M u s w))
    (he : Cost T E.2 J) (hf : Cost T F.2 j)
    (hg : Cost T (X (2*delta L u*width M u w) (width M u w)).2 l) :
    let z := pack N L M u s w
    Cost T (fork X T M u w z E F).2 (J+j+ordinaryCost M N b₀+3*l) := by
  intro z
  have p := (RowRecursionPrice.scale x).2.2.2
  have n := up_pos x
  have hu : u≤2*M := x.site.trans (by omega)
  have a := prepare_charge (E:=E) p n hu (min_le_left _ _) he
  have b := linear x (narrow_four q) (fun _ => F) (Substitution.request X) hf (request_bill (X:=X) x hm hg)
  rw [fork_eq X p n]
  have g := serial (x:=prepare p n u E) (y:=lower X T z F) a b
  exact g.relax (by unfold ordinaryCost; omega)

open Branch (Setup clocks ledger unitCost base ordinary_bound)
theorem payment (env : Substitution.Selective.Context V T table t K e L m d α) (hy : Costs T X Y₀)
    (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Cost T E.2 J) (hf : Cost T F.2 j) :
    let z := pack (L^2) L M u s w
    Cost T (fork X T M u w z E F).2
      (J+j+base*(M*unitCost e L)+calls Y₀ L M u w) := by
  intro z
  have b := fork_charge (X:=X) (E:=E) (F:=F) x ((Nat.cast_le.mpr h).trans (Substitution.Selective.clocks env).2.2.2)
    (Substitution.Selective.ledger env x h hw) he hf (hy _ _)
  have f := ordinary_bound env.large (h.trans env.finite) e
  apply b.relax
  unfold calls unitCost
  omega

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Width
section

/-! Read the register bound from the ordered execution on each actual code. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)

theorem call_width (hT : Ordered V T t K e) (hn : K ≤ N)
    (h : Input L M r v) {a : Call} (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    (T (PermutationNetwork.key N (PermutationNetwork.recover L r v a))).1 ≤ M*N^e := by
  obtain ⟨hx,he⟩ := PermutationNetwork.recover_call h ha
  let b := PermutationNetwork.recover L r v a
  have hv' : Valid M r N (RowHalvingPrint.decode b) := by rw [show RowHalvingPrint.decode b = a from he]; exact hv
  obtain ⟨hp,hb⟩ := PermutationNetwork.denominator h hx hv'
  have hz : -((b.2.2.1:ℝ)/b.2.2.2) = a.z := congrArg Call.z he
  have hm : b.1.1 = M := (congrArg (fun c : Call => c.change.cap) he).trans hv.1
  have hd : b.1.2.1 = a.change.alphabet := congrArg (fun c : Call => c.change.alphabet) he
  have hw : b.1.2.2.1 = a.change.limit := congrArg (fun c : Call => c.change.limit) he
  have hD : b.2.1 = a.D := congrArg Call.D he
  obtain ⟨G,R,δ,hg,hs⟩ := hi
  have q := hT N hn M a.change.alphabet a.change.limit a.D b.2.2.1 b.2.2.2 lib G R δ
  dsimp only at q
  rw [hz] at q
  obtain ⟨⟨_,ht⟩,_⟩ := q (PermutationNetwork.valid_input h hv) hp hb hg hs
  unfold b at hm hd hw hD
  rw [PermutationNetwork.key,hm,hd,hw,hD]
  exact ht.1

theorem label_bound (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A) :
    ∀ b ∈ PermutationCalls.codes L M r v A, MainTensor.Live.liveCost T b ≤ M*(L^2)^e := by
  intro b h
  unfold MainTensor.Live.liveCost
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have h₁ : decode z ∈ calls L M r v (explicitJ L M r A) := by
    rw [← RowHalvingPrint.callCode_eq]
    exact List.mem_map_of_mem hz
  have ok := (PermutationNetwork.accuracy x ha hB hb).1 _ h₁
  have p := call_width hT hn x h₁ ok (hs _ h₁)
  rw [PermutationNetwork.recover_token x hz] at p
  rw [(RowEncoding.tag_read L (z,A)).2]
  exact p

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Roll
section

/-! Count a permutation with both child lists present. The equality of transcript lengths cancels all gates inside the shared rows. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open MainTensor.Live (Active liveCost billed_active)
open TransformReduction (Machine)
open InteractionLayerNext (chain Trace)
open InteractionLayerNext.Rows (directed)
open RowEncoding (Lock)
variable {T V : Machine} {J J' K K' n m : ℕ} {x y : Cell} {c f : Circuit n}

open MainTensor.Live (liveCost)
open RowEncoding (locked_length)
variable {L M r v A : ℕ}

theorem after_weight (f : ℕ → ℕ) (a b : List ℕ) :
    ((PermutationCalls.after L M r v A a b).map f).sum =
      ((PermutationCalls.codes L M r v A).map f).sum+(a.map f).sum+(b.map f).sum := by
  rw [PermutationCalls.codes_eq]
  simp only [PermutationCalls.after,PermutationCalls.tailKeys,List.map_append,List.sum_append,
    List.map_reverse,List.sum_reverse,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem roll_cost {u x y z : Cell} {p q s h : ℕ}
    (a : Cost T x.2 p) (b : Cost T y.2 q)
    (f : ∀ l₁ l₂ j₁ j₂, Billed (Extended (Lock T)) x.2 j₁ l₁ →
      Billed (Extended (Lock T)) y.2 j₂ l₂ →
      PermutationCalls.Has T u (PermutationCalls.after L M r v A l₁ l₂))
    (g : PermutationCalls.Budget T z (PermutationCalls.codes L M r v A) s)
    (eq : u.2.length = z.2.length+x.2.length+y.2.length)
    (w : ((PermutationCalls.codes L M r v A).map (liveCost T)).sum ≤ h) :
    Cost T u.2 (s+h+p+q) := by
  obtain ⟨j,l₁,h₁,k₁⟩ := a
  obtain ⟨k,l₂,h₂,k₂⟩ := b
  obtain ⟨c,hc⟩ := f l₁ l₂ j k h₁ h₂
  obtain ⟨d,hd,hg⟩ := g
  rw [locked_length hc,locked_length hd,locked_length h₁,locked_length h₂,after_weight] at eq
  refine ⟨_,_,hc,?_⟩
  rw [after_weight]
  omega

theorem total_width {l : List ℕ} {b : ℕ} (h : ∀ z ∈ l,liveCost T z≤b) :
    (l.map (liveCost T)).sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))) (h x (by simp))

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Perm
section

/-! Both capacities and all six child occurrences in the permutation subroutine. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family endcap block block_at six total device)
open Model QueryPhysical SmallUniform
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X Y : Family}

theorem named (hy : Costs T X Y) (hd : 2≤d) (hw : 1≤w)
    (h : d*w ≤ M) (hm : (M:ℝ)≤Real.exp N) (v : ℕ) :
    Cost T (endcap X N d w v).2 (Lane.coefficient*M*(N+2)^5 + 3*(Y (d*w) v).2.length) :=
  full_bill (X:=fun n _ => X n v) hd hw h hm (hy _ _)

theorem tariff (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : Substitution.Selective.InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    Cost T (Substitution.device X T (job L M r v A i)).2
      (constant * scale M (L^2) e + total Y L M r v) := by
  let z := job L M r v A i
  have p := Substitution.Selective.equipped h x ha hB hb
  have hm := (PermutationCalls.closing x ha hB hb p).1
  have hd := (RowHalvingScale.data x).2.2.2.2.2.1
  have hv := (RowHalvingScale.cut x).2.2.2.1
  obtain ⟨_,_,_,_,a,b,_⟩ := RowHalvingScale.areas x
  have cp : Cost T (block X 3 z).2
      (Lane.coefficient*M*(L^2+2)^5+3*(Y (rect L M r v) v).2.length) := by
    unfold z
    rw [block_at]
    exact named hy (d:=3*delta L r) (by omega) hv b hm v
  have cq : Cost T (block X 2 z).2
      (Lane.coefficient*M*(L^2+2)^5+3*(Y (boundary L M r v) v).2.length) := by
    unfold z
    rw [block_at]
    exact named hy (d:=2*delta L r) (by omega) hv a hm v
  have w := total_width (label_bound ho hn x ha hB hb p)
  rw [Permutation.label_count] at w
  have eq := Permutation.delta_device T (block X 3) (block X 2) z
  have idle := Permutation.removed ht ho hn x ha hB hb p hp i
  have run := roll_cost (x:=block X 3 z) (y:=block X 2 z) cp cq
    (fun l₁ l₂ j₁ j₂ f₁ f₂ =>
      (PermutationCalls.ledger ht ho hn x ha hB hb p hp i PermutationPreparation.machine
        (block X 3) (block X 2) (x:=l₁) (y:=l₂)
        (b:=j₁+6*(block X 3 z).1) (c:=j₂+6*(block X 2 z).1)
        ⟨j₁,f₁,le_rfl⟩ ⟨j₂,f₂,le_rfl⟩).has) idle eq w
  have hg := (Permutation.budget x ha hB hb e).1
  apply run.relax
  rw [six]
  unfold Permutation.material Permutation.area at hg
  omega

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Turn
section

/-! Both orientations and the terminal inverse permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family endcap block block_at six total device)
open Model QueryPhysical SmallUniform
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X Y : Family}
open InteractionLayerNext.Rows (directed)
open SignedTransposition (steps tableaux images exchanged_job)
open Substitution (portFee siteFee orient)
open Permutation (start)
variable {E : Cell} {a : ℝ} {J k : ℕ}

theorem steps_paid {E P Q : Cell} (L r w A i M : ℕ) (he : Cost T E.2 J)
    (hp : Cost T P.2 j) (hq : Cost T Q.2 k) :
    Cost T (steps (job L M r w A i) E P Q).2
      (J+j+k+(SignPost.cost M+SignSort.preCost M)) := by
  let z := job L M r w A i
  have ht := Cost.gates T (tableaux z).2
  have hs := Cost.gates T (images z).2
  have pa := serial (x:=tableaux z) (y:=E) ht he
  have pb := serial (y:=directed P true) pa hp.dagger
  have pc := serial (y:=images z) pb hs
  have pf := serial (y:=Q) pc hq
  have h := SignedTransposition.price L M r w A i
  apply pf.relax
  unfold z
  omega

theorem site_port (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (h : Substitution.Selective.InstalledAt V table t L M)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M r w) (i : ℕ) :
    Cost T (Substitution.device X T (job L M r w ⌈a⌉₊ i)).2 (portFee Y L M r w e) := by
  obtain ⟨hn,hb,hr⟩ := Permutation.stages hL
  have hg := tariff hy ht ho hn x hx hB hb h (ha.trans_le (Nat.le_ceil a)) i
  unfold Permutation.scale at hg
  rw [← pow_mul] at hg
  exact hg

theorem oriented (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (h : Substitution.Selective.InstalledAt V table t L M)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M r w) (y : Input L M w r)
    (i : ℕ) (hp : Cost T E.2 J) :
    Cost T (orient X T (job L M r w ⌈a⌉₊ i) E).2 (J+siteFee Y L M r w e) := by
  have p := site_port hy ht ho h ha hB hx hL x i
  rw [Nat.mul_comm] at hx
  have q := site_port hy ht ho h ha hB hx hL y i
  dsimp only [orient]
  rw [exchanged_job]
  have hf := steps_paid (E:=E) (P:=Substitution.device X T (job L M w r ⌈a⌉₊ i))
    (Q:=Substitution.device X T (job L M r w ⌈a⌉₊ i)) L r w ⌈a⌉₊ i M hp q p
  exact hf.relax (by unfold siteFee;omega)

theorem closing (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (h : Substitution.Selective.InstalledAt V table t L M)
    (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (hp : Cost T E.2 J) :
    Cost T (Substitution.close X T (job L M M w ⌈a⌉₊ i) E).2 (J+portFee Y L M M w e) := by
  have p := site_port hy ht ho h ha hB hx hL x i
  let u := Substitution.device X T (job L M M w ⌈a⌉₊ i)
  have end_cost (v : Cell) {k : ℕ} (hv : Cost T v.2 k) :
      Cost T (Splice.terminal E v).2 (J+k) :=
    serial (x:=E) (y:=directed v true) hp (Cost.direction (x:=v) hv true)
  delta Substitution.close
  exact end_cost u p

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Sites
section

/-! One bound per leaf, split and change of orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family siteFee portFee bill bill_append sameChild debit_row calls turn split compile circuit volume volume_eq)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable {Y₀ : Family}
variable (env : Substitution.Selective.Context V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : Costs T X Y₀ ∧ sameChild Y₀ d)
include env pr hX

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Cost T (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)).2
      (Substitution.bill Y₀ L m D [.leaf s w]) := by
  have hu : usable L m d := (usable_iff ..).mpr
    ⟨env.large,env.positive,env.narrow,env.finite⟩
  obtain ⟨_,_,hf⟩ := Splice.leaf_case pr.cheap pr.exponent hu env.bounded
    (Substitution.Selective.clocks env).2.1 hq ⌈α⌉₊ 0
  apply (Cost.gates T _).relax
  refine hf.trans ?_
  rw [Substitution.bill,load_one,Site.cap,mul_comm (Splice.baseFee C),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ pr.leaf).trans (Nat.le_add_right _ _)

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Cost T E.2 (Substitution.bill Y₀ L m D xs)) (b : Cost T F.2 (Substitution.bill Y₀ L m D ys)) :
    Cost T (Substitution.split X T L m s w u E F).2 (Substitution.bill Y₀ L m D (xs++[.extend u s w]++ys)) := by
  have g := payment env hX.1 (E:=E) (F:=F) x (min_le_left ..) hw a b
  have h := row_bill pr (min m (s*w))
  apply g.relax
  rw [bill_append,bill_append]
  have f : Substitution.bill Y₀ L m D [.extend u s w] =
      min m (s*w)*D + calls Y₀ L (min m (s*w)) u w := by
    rw [Substitution.bill,row_load,debit_row hX.2 L m u s w hw]
  rw [f]
  omega

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Cost T E.2 (Substitution.bill Y₀ L m D xs)) :
    Cost T (Substitution.turn X T L m ⌈α⌉₊ s w E).2 (Substitution.bill Y₀ L m D (xs++convertPair s w)) := by
  by_cases hg : s<w
  · have hl := env.large
    obtain ⟨x,y⟩ := Splice.pair_inputs (by omega : 2≤L) hg hv
    have u := hv (.perm s w false) (by simp [convertPair,hg])
    have hw : w≤d := u.2.1
    have a := hw.trans env.narrow
    have q := oriented hX.1 env.printed env.ordered (env.loaded (min_le_left _ _)) env.accuracy
      (B:=2) (by norm_num) (Substitution.Selective.area env (hg.le.trans a) a) env.clock x y 0 (E:=E) ha
    rw [turn,if_pos hg,bill_append]
    exact q.relax (Nat.add_le_add_left (Substitution.signed (X:=Y₀) pr hg
      (env.positive.trans env.narrow) env.finite hl (by have := (RowHalvingScale.data x).2.2.1;omega)) _)
  · rw [Substitution.turn,if_neg hg,convertPair,if_neg hg,List.append_nil]
    exact ha

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Root
section

/-! Fold the register bound over the entire rectangular plan, including the direct base case. -/
set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family siteFee portFee bill bill_append sameChild debit_row calls turn split compile circuit volume volume_eq)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable {Y₀ : Family}
variable (env : Substitution.Selective.Context V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : Costs T X Y₀ ∧ sameChild Y₀ d)
include env pr hX

def cellCost (T : Machine) (c : Cell) (k : ℕ) := Cost T c.2 k

attribute [local irreducible] Cost Substitution.bill Splice.leaf Substitution.split Substitution.turn Substitution.close
theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    cellCost T (Substitution.compile X T L m ⌈α⌉₊ j s v) (Substitution.bill Y₀ L m D (sites L m j s v)) := by
  have hl := env.large
  have good := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  induction plan with
  | @leaf j s v hv ho hm hw hs =>
    simp only [sites,Substitution.compile,if_pos hs] at mem ⊢
    exact leaf_ok env pr hX (mem _ (by simp))
  | @node j s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    have x : RowRecursionPrice.Input L (min m (s*v)) u s v :=
      ⟨by omega,hc.transposeUpper.1,hc.rowCut.2.2.1,hc.rowCut.2.2.2.1,
        hc.transposeUpper.2,hc.rowCut.2.2.2.2,min_le_right _ _⟩
    have hy : RowRecursionPrice.rows L u s = p := (RowRecursionPrice.cut_ok x).2.2.2.2.2.1.trans hp.symm
    have hz : width (min m (s*v)) u v = w := hw'.symm
    simp only [sites,Substitution.compile,if_neg (not_le.mpr hs),← hu,← hp,← hw',hz] at mem ⊢
    have f := iha (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have g := ihb (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have e := turn_ok env pr hX (s:=u) (w:=v)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) f
    have k := turn_ok env pr hX (s:=p) (w:=w)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) g
    refine split_ok env pr hX x hw e ?_
    exact k

theorem root :
    cellCost T (Substitution.circuit X T L m d ⌈α⌉₊) (Substitution.bill Y₀ L m D (RecursionNode.program L m d)) := by
  by_cases h : m ≤ (L^5)^4
  · let E := Splice.small (job L m m d ⌈α⌉₊ 0)
    have hl := env.large
    have hm := env.positive.trans env.narrow
    obtain ⟨hc,_,_⟩ := Splice.direct_case pr.cheap (by omega) h (Substitution.Selective.clocks env).2.1 d ⌈α⌉₊ 0
    simp only [Substitution.circuit,RecursionNode.program,if_pos h]
    unfold cellCost
    apply (Cost.direction (x:=E) (Cost.gates T _) true).relax
    refine hc.trans ?_
    rw [Substitution.bill,load_one,Site.cap,mul_comm C m,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ pr.small).trans (Nat.le_add_right ..)
  have hl := env.large
  have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega : 4≤L) _)
  obtain ⟨a,pl⟩ := Encoding.plan_exists hb env.positive env.narrow le_rfl le_rfl
    (Encoding.logarithmic_depth (by omega) env.narrow env.finite)
  have q := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  simp only [RecursionNode.program,if_neg h] at q
  have r := Splice.valid_perm (by omega : 2≤L) (q (.perm m d true) (by simp))
  have k : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m env.positive)
  rw [k] at r
  have p := induction_tree env pr hX pl (by
    intro j hj
    simp only [RecursionNode.program,if_neg h]
    exact List.mem_append_left _ hj)
  have f := closing hX.1 env.printed env.ordered (env.loaded le_rfl) env.accuracy
    (B:=2) (by norm_num) (Substitution.Selective.area env le_rfl env.narrow) env.clock r 0
    (E:=Substitution.compile X T L m ⌈α⌉₊ (12*L) m d) p
  simp only [Substitution.circuit,RecursionNode.program,if_neg h]
  unfold cellCost
  apply f.relax
  rw [bill_append]
  exact Nat.add_le_add_left (Substitution.root_cost (X:=Y₀) pr env.positive _) _

end FourierSchur.RecursiveCompiler.TensorLive

end
end
