import FourierSchur.AlphabetCircuits.Port
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.RowOperations.RowHalvingPaidAssembly

-- Digital Pulse Edge TM Matrix Outside
section

/-! Framing lemmas for the matrix interval. Equality away from that interval suffices for exact uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input value)
variable {r b τ : ℕ}

namespace Board
variable (B : Board n r b k w τ)

variable {s t : Bits n} {x : Input r k τ} {z : ℤ} {v : Site b → BitVec w}

theorem Outside.ext {B : Board n r b k w τ} (h : B.Outside s t)
    (hs : B.Values s v) (ht : B.Values t v) : t = s := by
  funext i
  by_cases he : ∀ p, i.val < (B.target p).start ∨ (B.target p).start+w ≤ i.val
  · exact h i he
  push Not at he
  obtain ⟨p,h₁,h₂⟩ := he
  rw [ht p i h₁ h₂,hs p i h₁ h₂]

theorem Outside.trans {B : Board n r b k w τ} {u : Bits n} (h : B.Outside s t)
    (g : B.Outside t u) : B.Outside s u := fun i hi => (g i hi).trans (h i hi)

theorem Outside.symm {B : Board n r b k w τ} (h : B.Outside s t) :
    B.Outside t s := fun i hi => (h i hi).symm

theorem Outside.record {B : Board n r b k w τ} (h : B.Outside s t)
    (Y : Field n j) (d : BitVec j) : B.Outside (write Y s d) (write Y t d) := by
  intro i hi
  rw [write,write,h i hi]

theorem Outside.early {B : Board n r b k w τ} (h : B.Outside s t)
    {i : Fin n} (hi : i.val < B.base) : t i = s i := by
  apply h
  intro p
  exact .inl (hi.trans_le (B.output_start _ _ _))

theorem Outside.late {B : Board n r b k w τ} (h : B.Outside s t)
    {i : Fin n} (hi : B.D.S.F.start ≤ i.val) : t i = s i := by
  apply h
  intro p
  exact .inr (Nat.le_trans (B.output_end _ _ _) hi)

theorem Outside.clock {B : Board n r b k w τ} (h : B.Outside s t)
    {Y : Field n j} (hy : Y.start+j ≤ B.base)
    {u : BitVec j} (hu : Holds Y s u) : Holds Y t u := by
  intro i hi hi'
  rw [h.early (hi'.trans_le hy),hu i hi hi']

theorem Outside.scratch {B : Board n r b k w τ} (h : B.Outside s t)
    {Y : Field n j} (hy : B.D.S.F.start ≤ Y.start)
    {u : BitVec j} (hu : Holds Y s u) : Holds Y t u := by
  intro i hi hi'
  rw [h.late (hy.trans hi),hu i hi hi']

theorem Values.recordLate {B : Board n r b k w τ} (h : B.Values s v)
    {Y : Field n j} (hy : B.D.S.F.start ≤ Y.start) (u : BitVec j) : B.Values (write Y s u) v :=
  fun p => (h p).before (Nat.le_trans (B.output_end _ _ _) hy) _

theorem run_to (h : B.Ready s x z) (hz : B.Values s (fun _ => 0))
    (ho : B.Outside s t) (hv : B.Values t (fun p => word p x z w)) :
    run B.device (ket s) = ket t := by
  obtain ⟨u,hu,h₁,h₂⟩ := B.action h hz
  rw [hu,(ho.symm.trans h₁).ext hv h₂]

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Address
section

/-! A TM2 family computes every source and destination address of each real or imaginary word directly from the binary indices. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input value)
variable {r b τ : ℕ}

namespace Board
variable (B : Board n r b k w τ)

variable {N R B₀ K W T : ℕ → ℕ}
  {P : ∀ q, Board (N q) (R q) (B₀ q) (K q) (W q) (T q)}
  {I J : ∀ q, Fin (R q)}

structure Schedule (P : ∀ q, Board (N q) (R q) (B₀ q) (K q) (W q) (T q)) : Prop where
  slot : SlotWires (fun q => (P q).D)
  rank : Fast R
  size : Fast B₀
  bits : Fast K
  time : Fast T
  output : Fast (fun q => (P q).base)

theorem Schedule.reindex (h : Schedule P) {f : ℕ → ℕ} (hf : Fast f) :
    Schedule (N:=fun q => N (f q)) (R:=fun q => R (f q)) (B₀:=fun q => B₀ (f q))
      (K:=fun q => K (f q)) (W:=fun q => W (f q)) (T:=fun q => T (f q)) (fun q => P (f q)) :=
  ⟨h.slot.reindex hf,h.rank.comp hf,h.size.comp hf,h.bits.comp hf,h.time.comp hf,h.output.comp hf⟩

theorem component_fast (hr : Fast R) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (im : Bool) :
    Fast (fun q => (component (R q) im (I q) (J q)).val) := by
  simp only [component_val]
  exact nplus (nplus hj (nprod hr hi)) (nprod (nprod hr hr) (fast_const im.toNat))

theorem signal_fast (hr : Fast R) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (arr im : Bool) :
    Fast (fun q => (signal (R q) arr im (I q) (J q)).val) := by
  simp only [signal_val]
  exact nplus (component_fast hr hi hj im)
    (nprod (nprod (fast_const 2) (nprod hr hr)) (fast_const arr.toNat))

theorem Schedule.picked (h : Schedule P) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (lower im : Bool) :
    PickWires (D:=fun q => (P q).D) (K:=K)
      (fun q => (P q).pick (I q) (J q) lower im) := by
  refine ⟨h.bits,?_,fun x => ⟨minus lower im x,fun _ => rfl⟩⟩
  intro x
  exact nplus (nplus (fast_const 5) (nplus h.time (fast_const 2)))
    (nprod (signal_fast h.rank hi hj (x 3) (im ^^ x 4)) h.bits)

theorem Schedule.dest_fast (h : Schedule P) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (lower im : Bool) :
    Fast (fun q => ((P q).dest (I q) (J q) lower im).start) := by
  have hx : Fast (fun q => (row (P q).hr (I q) (J q) lower).val) := by
    cases lower <;> simp only [row,if_true,Bool.false_eq_true,if_false,Fin.val_castLE,
      high_val,low_val]
    · exact hj
    · exact nplus hi h.rank
  have hy : Fast (fun q => (col (P q).hr (I q) (J q) lower).val) := by
    cases lower <;> simp only [col,if_true,Bool.false_eq_true,if_false,Fin.val_castLE,
      high_val,low_val]
    · exact nplus hi h.rank
    · exact hj
  exact nplus h.output
    (nprod (component_fast h.size hx hy im) h.slot.product.addresses.w)

theorem Schedule.gate_uniform (h : Schedule P) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (lower im : Bool) :
    Uniform parameters N (fun q => (P q).gate (I q) (J q) lower im) := by
  have hp := (h.picked hi hj lower im).uniform h.slot
  have hw := h.slot.product.addresses
  have hc := Copy.uniform (D:=fun q => (P q).save (I q) (J q) lower im)
    hw.n hw.w hw.w hw.x (h.dest_fast hi hj lower im)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hp hc) (TMAdjoint.uniform_dagger hp)

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Forward
section

/-! # Reading a padded group count and writing only a valid load -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
variable {m n p : ℕ}

namespace Shape
variable (S : Shape) (z : Bits S.a) (k : ℕ) (w : Fin S.t → ℕ)

theorem absent (x : Bits m) : Field.get x m = false := by
  rw [Field.get,dif_neg (Nat.lt_irrefl _)]

theorem query_ok (hk : k < 2^S.d) (v : BitVec (S.p+1)) (hv : v.toNat = k) :
    regs (S.source z k w) ∘ S.query = pins v false := by
  have h := (Field.at_get (S.source z k w)).right.left
  simp only [Nat.zero_add] at h
  have e : regs (S.source z k w) ∘ S.query =
      take (testWidth S.p) (Field.get (S.source z k w)) S.queryAt := by
    funext i
    rw [Function.comp_apply,query,regs,join_left,get_clean]
    rfl
  rw [e,queryAt,Field.take_cut (m:=1+(S.p+1)),h.resize_label (absent _) hk,
    Field.take_empty (absent _),← hv,Field.label_bitvec]
  unfold pins
  have h₀ : join (Empty.one false) (zeros (S.p+1)) = zeros (1+(S.p+1)) :=
    FlagFourier.join_zero _ _
  rw [h₀]

theorem forward_read (hk : k < 2^S.d) (hw : ∀ i, w i < 2^S.u) :
    take S.out (Field.get (S.source z k w)) S.forwardAt = S.result z k w true := by
  have h := Field.at_get (S.source z k w)
  have h₁ := h.left
  have h₂ := h.right.left
  have h₃ := h.right.right
  simp only [Nat.zero_add] at h₂ h₃
  unfold forwardAt loadAt result packet out load
  rw [Field.take_cut,Field.take_cut,Field.take_cut,Field.take_cut,Field.take_cut]
  have h₀ := absent (S.source z k w)
  rw [h₁.read,h₂.resize_label h₀ hk,Field.take_empty h₀,h₂.resize_label h₀ hk,
    h₃.letters_read h₀ hw,if_pos (Eq.refl true)]

def masked (x : Bits S.out) (b : Bool) : Bits S.out := fun i => (S.always i || b) && x i

theorem remove (h : Bits (S.p+1)) (v : Bits S.load) (b : Bool) :
    S.masked (join z (join h v)) b = join z (join h (if b then v else zeros S.load)) := by
  apply bits_ext
  · intro i
    have ht : S.always (left S.a ((S.p+1)+S.load) i) = true :=
      decide_eq_true (by change i.val < _; omega)
    rw [masked,ht,Bool.true_or,Bool.true_and,join_left,join_left]
  intro i
  obtain ⟨u,rfl⟩ := (flat (S.p+1) S.load).surjective i
  cases u with
  | inl u =>
    let j := right S.a ((S.p+1)+S.load) (left (S.p+1) S.load u)
    have ht : S.always j = true := decide_eq_true (by change S.a+u.val < _; omega)
    change S.masked _ b j = join _ _ j
    rw [masked,ht,Bool.true_or,Bool.true_and]
    dsimp only [j]
    rw [join_right,join_right,join_left,join_left]
  | inr u =>
    let j := right S.a ((S.p+1)+S.load) (right (S.p+1) S.load u)
    have ht : S.always j = false := decide_eq_false (by change ¬S.a+(S.p+1+u.val) < _; omega)
    change S.masked _ b j = join _ _ j
    rw [masked,ht,Bool.false_or]
    dsimp only [j]
    rw [join_right,join_right,join_right,join_right]
    cases b <;> rfl

theorem forward_ok (hk : k < 2^S.d) (hw : ∀ i, w i < 2^S.u) (b : Bool) :
    target S.always S.forward (S.source z k w) b = S.result z k w b := by
  have e : target S.always S.forward (S.source z k w) b =
      S.masked (take S.out (Field.get (S.source z k w)) S.forwardAt) b := by
    funext i
    rw [target,forward,get_clean]
    rfl
  rw [e,S.forward_read z k w hk hw,result,result,if_pos (Eq.refl true),S.remove]

end Shape
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Init
section

/-! Explicit signed time and normalized coefficient operands for the entire matrix program. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input)
open BitCircuit (code)
variable {r b τ d : ℕ}

theorem Before.lo {X : Field n k} {Y : Field n w} (h : Before X Y) :
    X.start ≤ Y.start := (Nat.le_add_right _ _).trans h

theorem Holds.suffix {s : Bits n} {a : ℕ} (hz : ∀ i : Fin n, a ≤ i.val → s i = false)
    (Y : Field n k) (hy : a ≤ Y.start) : Holds Y s 0 := by
  intro i hi _
  rw [hz i (hy.trans hi)]
  simp

structure Loader (n r b k w τ d : ℕ) where
  B : Board n r b k w τ
  Z : Field n d
  M : Multiply n w
  hd : 0 < d
  fz : Before B.D.S.Bank Z
  za : Before Z M.A
  out : M.L.X = B.D.A

namespace Loader
variable (L : Loader n r b k w τ d)

theorem time_end : 5+(τ+2) ≤ L.B.base :=
  (Nat.le_add_right (dataStart τ) _).trans L.B.src

def time : Field n (τ+2) :=
  ⟨5,L.time_end.trans ((Nat.le_add_right _ _).trans L.B.fit)⟩

theorem clock_before : Before L.time L.B.D.S.Bank :=
  (Nat.le_add_right (dataStart τ) _).trans L.B.flag

theorem flag_z : L.B.D.S.F.start ≤ L.Z.start := L.fz.lo

def zcopy : Copy n d w :=
  ⟨L.Z,L.M.A,L.hd,L.M.L.pos,.inl L.za⟩

def tcopy : Copy n (τ+2) w :=
  ⟨L.time,L.M.B,by omega,L.M.L.pos,
    .inl (((L.clock_before.trans L.fz).trans L.za).trans L.M.ab)⟩

structure Inputs (s : Bits n) (x : Input r k τ) : Prop where
  header : Header s (switches x)
  clock : Holds L.time s x.1.2.2.2.2.2
  axes : ∀ arr im i j, Holds (L.B.axis arr im i j) s (Board.coord x arr im i j)
  blank : ∀ i : Fin n, L.B.D.S.F.start ≤ i.val → s i = false

theorem Inputs.replace {L : Loader n r b k w τ d} {s t : Bits n} {x : Input r k τ}
    (h : L.Inputs s x) (ho : L.B.Outside s t) : L.Inputs t x := by
  refine ⟨?_,ho.clock L.time_end h.clock,?_,fun i hi => (ho.late hi).trans (h.blank i hi)⟩
  · intro j i hi
    have := L.B.min_base
    rw [ho.early (show i.val < L.B.base by omega),h.header j i hi]
  · intro arr im i j
    exact ho.clock (L.B.axis_end arr im i j) (h.axes arr im i j)

def prelude (P : Circuit d) :=
  L.Z.atField P ++ L.zcopy.device ++ L.tcopy.device ++ L.M.device

def operands (s : Bits n) (x : Input r k τ) (z : BitVec d) :=
  write L.M.B (write L.M.A (write L.Z s z) (z.signExtend w))
    (BitVec.ofInt w (Arithmetic.number x))

def prepared (s : Bits n) (x : Input r k τ) (z : BitVec d) :=
  write L.M.L.X (L.operands s x z) (BitVec.ofInt w (z.toInt * Arithmetic.number x))

def device (P : Circuit d) := L.prelude P ++ L.B.device ++ dagger (L.prelude P)

theorem init_run {P : Circuit d} {s : Bits n} {x : Input r k τ} {z : BitVec d}
    (h : L.Inputs s x) (hp : run P (ket (NandCompiler.zeros d)) = ket (code z)) :
    run (L.prelude P) (ket s) = ket (L.prepared s x z) := by
  have hz := Holds.suffix h.blank L.Z L.flag_z
  have h₁ : L.B.D.S.F.start ≤ L.M.A.start := L.flag_z.trans L.za.lo
  have h₂ := h₁.trans L.M.ab.lo
  have ha := (Holds.suffix h.blank _ h₁).after L.za z
  have hb := ((Holds.suffix h.blank _ h₂).after (L.za.trans L.M.ab) z).after L.M.ab (z.signExtend w)
  have ht := (h.clock.before (L.clock_before.trans L.fz) z).before
    ((L.clock_before.trans L.fz).trans L.za) (z.signExtend w)
  have hZ : run L.zcopy.device (ket (write L.Z s z)) =
      ket (write L.M.A (write L.Z s z) (z.signExtend w)) :=
    L.zcopy.action (written _ _ _) ha
  have hT : run L.tcopy.device (ket (write L.M.A (write L.Z s z) (z.signExtend w))) =
      ket (L.operands s x z) := L.tcopy.action ht hb
  have hh {m : ℕ} {X : Field n m} (hx : Before L.M.B X) : Holds X (L.operands s x z) 0 :=
    (((Holds.suffix h.blank _ (h₂.trans hx.lo)).after
      ((L.za.trans L.M.ab).trans hx) _).after (L.M.ab.trans hx) _).after hx _
  have hm := L.M.action
    ((written L.M.A (write L.Z s z) (z.signExtend w)).before L.M.ab
      (BitVec.ofInt w (Arithmetic.number x))) (written _ _ _) (hh L.M.bx)
    (hh (L.M.bx.trans L.M.L.xy)) (hh (L.M.bx.trans L.M.L.xc))
  rw [show (0 : BitVec w) + (z.signExtend w * BitVec.ofInt w (Arithmetic.number x)) = _ from
    BitVec.zero_add _] at hm
  rw [prelude,run_append,run_append,run_append,L.Z.init hp hz,hZ,hT,prepared,BitVec.ofInt_mul]
  exact hm

end Loader

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Printer
section

/-! A binary TM prints all four rectangular gate scans, including every arithmetic operation, the case selection and all reverse passes. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input value)
variable {r b τ : ℕ}

namespace Board
variable (B : Board n r b k w τ)

variable {N R B₀ K W T : ℕ → ℕ}
  {P : ∀ q, Board (N q) (R q) (B₀ q) (K q) (W q) (T q)}
  {I J : ∀ q, Fin (R q)}

def point (hr : 0 < r) (j : ℕ) : Fin (r*r) :=
  ⟨min j (r*r-1),by have := Nat.mul_pos hr hr; omega⟩

def rect (lower im : Bool) :=
  B.trail ((List.finRange (r*r)).map (fun i => (lower,im,i)))

theorem range_point (hr : 0 < r) :
    (List.range (r*r)).map (point hr) = List.finRange (r*r) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,List.getElem_finRange]
  apply Fin.ext
  change min i (r*r-1) = i
  simp only [List.length_finRange] at hj
  omega

theorem rect_as_range (hr : 0 < r) (lower im : Bool) :
    B.rect lower im = (List.range (r*r)).flatMap (fun j =>
      B.gate (fst (point hr j)) (snd (point hr j)) lower im) := by
  rw [rect,trail,← range_point hr,List.map_map,List.flatMap_map]
  rfl

theorem rect_nodes (lower im : Bool) : r*r ≤ (B.rect lower im).length := by
  have ht := (B.trail_cost ((List.finRange (r*r)).map (fun i => (lower,im,i)))).1
  rw [List.length_map,List.length_finRange] at ht
  exact (Nat.le_mul_of_pos_right _ B.D.L.pos).trans ht

theorem decomposition : B.device =
    ((B.rect false false ++ B.rect false true) ++ B.rect true false) ++ B.rect true true := by
  simp [device,rect,plan,List.product,trail,List.flatMap_append,List.flatMap_map,
    Function.comp_def,List.append_assoc]

theorem tabulate {M : ℕ → ℕ} (G : ∀ q, ℕ → Circuit (N q)) (E : ∀ q, Circuit (N q))
    (hn : Fast N) (hm : Fast M)
    (eqn : ∀ q, E q = (List.range (M q)).flatMap (G q)) (hc : ∀ q, M q ≤ (E q).length)
    (hu : Uniform parameters (fun z => N z.unpair.1) (fun z => G z.unpair.1 z.unpair.2)) :
    Uniform parameters N E := by
  have he : E = SmallUniform.rows G M := funext eqn
  rw [he]
  exact uniform_range G hn hm (fun q => (hc q).trans_eq (by rw [he])) hu

def atPoint (hr : 0 < r) (lower im : Bool) (j : ℕ) : Circuit n :=
  B.gate (fst (point hr j)) (snd (point hr j)) lower im

theorem div_eq (u : Fin (r*r)) : (fst u).val = u.val/r := rfl

theorem mod_eq (u : Fin (r*r)) : (snd u).val = u.val%r := rfl

theorem point_val (hr : 0 < r) (j : ℕ) : (point hr j).val = min j (r*r-1) := rfl

theorem quotient {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q / g q) := TMDiv.nat_div.comp (hf.pair hg)

theorem remainder {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q % g q) := TMDiv.nat_mod.comp (hf.pair hg)

theorem index_pair (hr : ∀ q, 0 < R q) (h : Fast R) :
    Fast (fun z : ℕ => (fst (point (hr z.unpair.1) z.unpair.2)).val) ∧
    Fast (fun z : ℕ => (snd (point (hr z.unpair.1) z.unpair.2)).val) := by
  simp only [div_eq,mod_eq,point_val]
  have hv := h.comp TMPair.unpair.fst
  have hm := clip_fast (nprod hv hv) TMPair.unpair.snd
  exact ⟨quotient hm hv,remainder hm hv⟩

theorem Schedule.item (h : Schedule P) (hr : ∀ q, 0 < R q) (lower im : Bool) :
    Uniform parameters (fun z => N z.unpair.1)
      (fun z => (P z.unpair.1).atPoint (hr z.unpair.1) lower im z.unpair.2) := by
  have hh := index_pair hr h.rank
  exact (h.reindex TMPair.unpair.fst).gate_uniform
    (I:=fun z => fst (point (hr z.unpair.1) z.unpair.2))
    (J:=fun z => snd (point (hr z.unpair.1) z.unpair.2)) hh.1 hh.2 lower im

theorem Schedule.rectangle (h : Schedule P) (hr : ∀ q, 0 < R q) (lower im : Bool) :
    Uniform parameters N (fun q => (P q).rect lower im) :=
  tabulate (fun q => (P q).atPoint (hr q) lower im) (fun q => (P q).rect lower im)
    h.slot.product.addresses.n (nprod h.rank h.rank)
    (fun q => (P q).rect_as_range (hr q) lower im)
    (fun q => (P q).rect_nodes lower im) (h.item hr lower im)

theorem Schedule.uniform (h : Schedule P) (hr : ∀ q, 0 < R q) :
    Uniform parameters N (fun q => (P q).device) := by
  simp only [decomposition]
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (h.rectangle hr false false) (h.rectangle hr false true))
    (h.rectangle hr true false)) (h.rectangle hr true true)

theorem Schedule.uniform_inverse (h : Schedule P) (hr : ∀ q, 0 < R q) :
    Uniform parameters N (fun q => dagger (P q).device) :=
  TMAdjoint.uniform_dagger (h.uniform hr)

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Reverse
section

/-! # The retained flag, length and load suffice to erase every old source wire -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
variable {m n p : ℕ}

theorem fresh_at (x : Bits m) (p : ℕ) (i : Fin (bank m p)) :
    fresh x p i = Field.get x i.val := by
  have h := fresh_pad x p (by unfold bank inputs; omega)
  rw [ReachPad_ket] at h
  exact congrFun (SmallUniform.ket_inj h).symm i

namespace Shape
variable (S : Shape) (z : Bits S.a) (k : ℕ) (w : Fin S.t → ℕ) (b : Bool)

theorem flag_clear :
    Field.get (S.result z k w b) S.blank = false := by
  have h := (Field.at_get (S.result z k w b)).right.left.right.zero
  simpa only [Nat.zero_add,blank] using h

theorem input_read :
    At (Field.get (S.result z k w b)) (S.a+(S.p+1))
      (if b then S.packet z k w else zeros S.load) := by
  have h := (Field.at_get (S.result z k w b)).right.right
  rw [Nat.zero_add] at h
  exact h

theorem kept (h₀ : b = false → ∀ i, w i = 0) :
    At (Field.get (S.result z k w b)) (S.a+(S.p+1)+S.a+S.s) (letters S.v w) := by
  have h := S.input_read z k w b
  cases b with
  | true => exact h.right.right
  | false =>
    have e : letters S.v w = zeros (S.t*S.v) := by
      funext j
      obtain ⟨⟨i,c⟩,rfl⟩ := (Hot.rows S.t S.v).surjective j
      rw [Field.letter_at,h₀ rfl]
      simp [zeros]
    have h₁ : At (Field.get (S.result z k w false)) (S.a+(S.p+1))
        (join (zeros S.a) (join (zeros S.s) (letters S.v w))) := by
      rw [e,FlagFourier.join_zero,FlagFourier.join_zero]
      exact h
    exact h₁.right.right

theorem restore_read (hk : k < 2^S.p) (hw : ∀ i, w i < 2^S.v)
    (h₀ : b = false → ∀ i, w i = 0) :
    take S.raw (Field.get (S.result z k w b))
      (cut S.a (loc 0) (cut S.d (resize S.blank S.a S.p)
        (wordAddr S.blank (S.a+(S.p+1)+S.a+S.s) S.v S.u))) = S.source z k w := by
  have h := Field.at_get (S.result z k w b)
  have h₁ := h.left
  have h₂ := h.right.left.left
  rw [Nat.zero_add] at h₂
  have h₃ := S.kept z k w b h₀
  have hc := S.flag_clear z k w b
  unfold raw
  rw [Field.take_cut,Field.take_cut,h₁.read,h₂.resize_label hc hk,h₃.letters_read hc hw]
  rfl

theorem reverse_ok (hk : k < 2^S.p) (hw : ∀ i, w i < 2^S.v)
    (h₀ : b = false → ∀ i, w i = 0) :
    S.result z k w b ∘ S.reverse = fresh (S.source z k w) S.p := by
  have h := S.restore_read z k w b hk hw h₀
  have hc := S.flag_clear z k w b
  have hz : S.result z k w b S.blankId = false := by
    rw [Field.get,dif_pos (show S.blank < S.out from S.blankId.isLt)] at hc
    exact hc
  funext i
  rw [Function.comp_apply,fresh_at]
  have he : S.result z k w b (S.reverse i) =
      Field.get (S.result z k w b) (S.reverseAt i.val) := by
    unfold reverse Field.get
    split
    · rfl
    exact hz
  rw [he,reverseAt,cut]
  conv_rhs => rw [Field.get]
  by_cases hi : i.val < S.raw
  · rw [if_pos hi,dif_pos hi]
    exact congrFun h ⟨i.val,hi⟩
  rw [if_neg hi,dif_neg hi]
  exact hc

end Shape
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Execute
section

/-! Execute the coefficient bank, signed time product, all matrix words and complete cleanup on every packed input. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input)
open BitCircuit (code)
variable {r b τ d : ℕ}
namespace Loader
variable (L : Loader n r b k w τ d)

variable {s t : Bits n} {x : Input r k τ} {z : BitVec d}

theorem initialized (h : L.Inputs s x) (z : BitVec d) :
    L.B.Ready (L.prepared s x z) x z.toInt := by
  have hp := L.B.D.S.start
  have hz : 5 ≤ L.Z.start := Nat.le_trans hp L.flag_z
  have ha := hz.trans L.za.lo
  have hb := ha.trans L.M.ab.lo
  have hx := hb.trans L.M.bx.lo
  have he {m : ℕ} {Y : Field n m} {u : BitVec m}
      (hy : Before Y L.Z) (hu : Holds Y s u) : Holds Y (L.prepared s x z) u :=
    (((hu.before hy _).before (hy.trans L.za) _).before
      ((hy.trans L.za).trans L.M.ab) _).before (((hy.trans L.za).trans L.M.ab).trans L.M.bx) _
  have hh {m : ℕ} {Y : Field n m} (hy : Before L.B.D.A Y) : Holds Y (L.prepared s x z) 0 := by
    rw [← L.out] at hy
    have he := L.M.bx.trans hy
    have hf := L.M.ab.trans he
    have hg := L.za.trans hf
    exact ((((Holds.suffix h.blank Y (L.flag_z.trans hg.lo)).after hg _).after hf _).after he _).after hy _
  refine ⟨⟨(((h.header.after L.Z hz _).after _ ha _).after _ hb _).after _ hx _,
    he L.fz (Holds.suffix h.blank _ le_rfl),?_,hh L.B.D.ab,
    hh ((L.B.D.ab.trans L.B.D.bx).trans L.B.D.L.xy),
    hh ((L.B.D.ab.trans L.B.D.bx).trans L.B.D.L.xc)⟩,hh (L.B.D.ab.trans L.B.D.bx),?_⟩
  · rw [← L.out]
    exact written _ _ _
  intro arr im i j
  have hu : Before (L.B.axis arr im i j) L.B.D.S.Bank :=
    (L.B.axis_end arr im i j).trans ((Nat.le_add_right _ _).trans L.B.dst)
  exact he (hu.trans L.fz) (h.axes arr im i j)

theorem preserves (x : Input r k τ) (z : BitVec d) {v : Board.Site b → BitVec w}
    (h : L.B.Values s v) : L.B.Values (L.prepared s x z) v := by
  have ha := L.flag_z.trans L.za.lo
  have hb := ha.trans L.M.ab.lo
  exact (((h.recordLate L.flag_z _).recordLate ha _).recordLate hb _).recordLate (hb.trans L.M.bx.lo) _

theorem execute {P : Circuit d} (h : L.Inputs s x)
    (hp : run P (ket (NandCompiler.zeros d)) = ket (code z))
    (hz : L.B.Values s (fun _ => 0)) (ho : L.B.Outside s t)
    (hv : L.B.Values t (fun p => Board.word p x z.toInt w)) :
    run (L.device P) (ket s) = ket t := by
  have ht : L.B.Outside (L.prepared s x z) (L.prepared t x z) :=
    (((ho.record L.Z _).record L.M.A _).record L.M.B _).record L.M.L.X _
  have hs := L.B.run_to (L.initialized h z) (L.preserves x z hz) ht (L.preserves x z hv)
  rw [device,run_append,run_append,L.init_run h hp,hs,← L.init_run (h.replace ho) hp,
    run_dagger,LinearIsometryEquiv.symm_apply_apply]

def charge (r w d : ℕ) := 2*(d + 2*w + (w+1)*(42*w)) + 4*(r*r)*Board.wordCost w

theorem length (P : Circuit d) : (L.device P).length ≤ charge r w P.length := by
  have := L.B.cost.2
  have := L.M.cost
  rw [device,List.length_append,List.length_append,dagger_cost,prelude,List.length_append,
    List.length_append,List.length_append,Copy.length,Copy.length,Field.length,charge]
  omega

end Loader

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Action
section

/-! # Physical output and clean inverse for arbitrary row data -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
variable {m n p : ℕ}

namespace Shape
variable (S : Shape) (z : Bits S.a) (k : ℕ) (w : Fin S.t → ℕ)

theorem action (ht : S.t+1 ≤ 2^S.p) (hk : k < 2^S.d) (hp : k < 2^S.p)
    (hw : ∀ i, w i < 2^S.u) (hv : ∀ i, w i < 2^S.v)
    (h₀ : S.t < k → ∀ i, w i = 0) :
    run S.circuit (ReachPad S.fits (ket (S.source z k w))) =
      ReachPad (Nat.le_add_left S.out S.memory) (ket (S.result z k w (decide (k ≤ S.t)))) := by
  let v := BitVec.ofNat (S.p+1) k
  let t := BitVec.ofNat (S.p+1) (S.t+1)
  have hk' : v.toNat = k := by
    rw [show v = BitVec.ofNat (S.p+1) k from rfl,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have ht' : t.toNat = S.t+1 := by
    have he : S.t+1 < 2^(S.p+1) := by rw [pow_succ]; omega
    rw [show t = BitVec.ofNat (S.p+1) (S.t+1) from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he]
  have hb : decide (v.toNat < t.toNat) = decide (k ≤ S.t) := by
    simp only [hk',ht',Nat.lt_succ_iff]
  have hg := S.forward_ok z k w hk hw (decide (k ≤ S.t))
  rw [← hb] at hg
  have hr := S.reverse_ok z k w (decide (v.toNat < t.toNat)) hp hv (by
    rw [hb]
    intro h
    exact h₀ (by simpa using h))
  have e := move S.positive S.query S.always S.forward S.reverse _ _ v t
    (S.query_ok z k w hk v hk') hg hr S.fits
  rw [hb,ht'] at e
  exact e

end Shape
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Shape
section

/-! A concrete seven-word arithmetic workspace shared by the initial product and all entries of the output matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

variable {a b r d τ : ℕ}

def product (hw : 0 < w) (h : a+5*w+1 ≤ n) : Multiply n w where
  A := ⟨a,by omega⟩
  B := ⟨a+w,by omega⟩
  L := {
    X := ⟨a+w+w,by omega⟩
    Y := ⟨a+w+w+w,by omega⟩
    C := ⟨a+w+w+w+w,by omega⟩
    pos := hw
    xy := le_rfl
    yc := le_rfl }
  ab := le_rfl
  bx := le_rfl

theorem product_fast {N A W : ℕ → ℕ} (hn : Fast N) (ha : Fast A) (hw : Fast W)
    (hp : ∀ q, 0 < W q) (h : ∀ q, A q+5*W q+1 ≤ N q) :
    ProductWires (fun q => product (hp q) (h q)) := by
  have hb := nplus ha hw
  have hx := nplus hb hw
  have hy := nplus hx hw
  exact ⟨⟨hn,hw,hx,hy,nplus hy hw⟩,ha,hb⟩

structure Shape where
  r : ℕ
  b : ℕ
  k : ℕ
  w : ℕ
  τ : ℕ
  d : ℕ
  pad : ℕ
  positive : 0 < r
  size : 2*r ≤ b
  axis : 0 < k
  word : 0 < w
  scale : 0 < d

namespace Shape
variable (S : Shape)

def start := source S.r S.k S.τ
def scratch := S.start + result S.b S.w + S.pad
def origin := S.scratch + 9 + S.d
def total := S.origin + 7*S.w + 1

def processor : Slot S.total S.w where
  toMultiply := product S.word (a:=S.origin+S.w+S.w) (by unfold total; omega)
  S := {
    F := ⟨S.scratch,by unfold total origin; omega⟩
    start := by change 0+5 ≤ S.scratch; unfold scratch start source dataStart; omega
    fits := by change S.scratch+3+(1+5) ≤ S.total; unfold total origin; omega }
  sa := by
    change S.scratch+9 ≤ S.origin+S.w+S.w
    unfold origin
    omega

def board : Board S.total S.r S.b S.k S.w S.τ where
  D := S.processor
  pos := S.axis
  hr := S.size
  base := S.start
  src := le_rfl
  dst := Nat.le_add_right _ _

def loader : Loader S.total S.r S.b S.k S.w S.τ S.d where
  B := S.board
  Z := ⟨S.scratch+9,by unfold total origin; omega⟩
  M := product S.word (a:=S.origin) (by unfold total; omega)
  hd := S.scale
  fz := le_rfl
  za := le_rfl
  out := rfl

def gates (P : Circuit S.d) := S.loader.device P

theorem length (P : Circuit S.d) :
    (S.gates P).length ≤ Loader.charge S.r S.w P.length :=
  S.loader.length P

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Address
section

/-! # Effective field boundaries and natural-index masks -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
variable {m n p : ℕ}
open PulseAddress (fdiv fmod)
variable {S : ℕ → Shape}

namespace Field
variable {o δ u v : ℕ → ℕ} {f g : ℕ → ℕ → ℕ}

def Address (f : ℕ → ℕ → ℕ) := ∀ {i : ℕ → ℕ}, Fast i → Fast (fun z => f z (i z))

theorem constant (ho : Fast o) : Address (fun z _ => o z) := fun _ => ho

theorem loc_fast (ho : Fast o) : Address (fun z => loc (o z)) := fun hi => fadd ho hi

theorem cut_fast (ho : Fast o) (hf : Address f) (hg : Address g) :
    Address (fun z => cut (o z) (f z) (g z)) := by
  intro i hi
  exact A2TM.choose (nat_lt.comp (hi.pair ho)) (hf hi) (hg (nat_sub.comp (hi.pair ho)))

theorem resize_fast (hδ : Fast δ) (ho : Fast o) (hu : Fast u) :
    Address (fun z => resize (δ z) (o z) (u z)) := by
  intro i hi
  exact A2TM.choose (nat_lt.comp (hi.pair hu)) (fadd ho hi) hδ

theorem words_fast (hδ : Fast δ) (ho : Fast o) (hu : Fast u) (hv : Fast v) :
    Address (fun z => wordAddr (δ z) (o z) (u z) (v z)) := by
  intro i hi
  exact resize_fast hδ (fadd ho (fmul hu (fdiv hi hv))) hu (fmod hi hv)

end Field

structure Effective (S : ℕ → Shape) : Prop where
  a : Fast (fun z => (S z).a)
  d : Fast (fun z => (S z).d)
  u : Fast (fun z => (S z).u)
  t : Fast (fun z => (S z).t)
  p : Fast (fun z => (S z).p)
  s : Fast (fun z => (S z).s)
  v : Fast (fun z => (S z).v)

namespace Effective
open FourierSchur.OriginalAlphabet.RowMove.Field
  (Address constant loc_fast cut_fast resize_fast words_fast)

theorem comp {f : ℕ → ℕ} (h : Effective S) (hf : Fast f) : Effective (fun z => S (f z)) :=
  ⟨h.a.comp hf,h.d.comp hf,h.u.comp hf,h.t.comp hf,h.p.comp hf,h.s.comp hf,h.v.comp hf⟩

theorem raw (h : Effective S) : Fast (fun z => (S z).raw) :=
  fadd h.a (fadd h.d (fmul h.t h.u))

theorem load (h : Effective S) : Fast (fun z => (S z).load) :=
  fadd h.a (fadd h.s (fmul h.t h.v))

theorem out (h : Effective S) : Fast (fun z => (S z).out) :=
  fadd h.a (fadd (fadd h.p (fast_const 1)) h.load)

theorem memory (h : Effective S) : Fast (fun z => (S z).memory) :=
  bank_fast h.raw h.p

theorem wires (h : Effective S) : Fast (fun z => (S z).wires) := fadd h.memory h.out

theorem queryAt (h : Effective S) : Address (fun z => (S z).queryAt) :=
  cut_fast (fadd h.p (fast_const 1)) (resize_fast h.raw h.a h.d) (constant h.raw)

theorem loadAt (h : Effective S) : Address (fun z => (S z).loadAt) :=
  cut_fast h.a (loc_fast (fast_const 0))
    (cut_fast h.s (resize_fast h.raw h.a h.d) (words_fast h.raw (fadd h.a h.d) h.u h.v))

theorem forwardAt (h : Effective S) : Address (fun z => (S z).forwardAt) :=
  cut_fast h.a (loc_fast (fast_const 0))
    (cut_fast (fadd h.p (fast_const 1))
      (cut_fast h.p (resize_fast h.raw h.a h.d) (constant h.raw)) h.loadAt)

theorem blank (h : Effective S) : Fast (fun z => (S z).blank) := fadd h.a h.p

theorem reverseAt (h : Effective S) : Address (fun z => (S z).reverseAt) :=
  cut_fast h.raw (cut_fast h.a (loc_fast (fast_const 0))
    (cut_fast h.d (resize_fast h.blank h.a h.p)
      (words_fast h.blank (fadd (fadd (fadd h.a (fadd h.p (fast_const 1))) h.a) h.s) h.v h.u)))
    (constant h.blank)

end Effective
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Uniform
section

/-! Uniform generation of the whole reversible matrix computation, including both sign extensions, the normalized coefficient and the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

structure Sizes (S : ℕ → Shape) : Prop where
  r : Fast (fun q => (S q).r)
  b : Fast (fun q => (S q).b)
  k : Fast (fun q => (S q).k)
  w : Fast (fun q => (S q).w)
  t : Fast (fun q => (S q).τ)
  d : Fast (fun q => (S q).d)
  pad : Fast (fun q => (S q).pad)

namespace Sizes

variable {S : ℕ → Shape} (h : Sizes S)
include h

theorem start : Fast (fun q => (S q).start) :=
  nplus (nplus (fast_const 5) (nplus h.t (fast_const 2)))
    (nprod (nprod (fast_const 2) (nprod (fast_const 2) (nprod h.r h.r))) h.k)

theorem output : Fast (fun q => result (S q).b (S q).w) :=
  nprod (nprod (fast_const 2) (nprod h.b h.b)) h.w

theorem scratch : Fast (fun q => (S q).scratch) :=
  nplus (nplus h.start h.output) h.pad

theorem origin : Fast (fun q => (S q).origin) :=
  nplus (nplus h.scratch (fast_const 9)) h.d

theorem total : Fast (fun q => (S q).total) :=
  nplus (nplus h.origin (nprod (fast_const 7) h.w)) (fast_const 1)

theorem processor : SlotWires (fun q => (S q).processor) :=
  ⟨product_fast h.total (nplus (nplus h.origin h.w) h.w) h.w
    (fun q => (S q).word) (fun q => by unfold Shape.total; omega),h.scratch⟩

theorem board : Board.Schedule (fun q => (S q).board) :=
  ⟨h.processor,h.r,h.b,h.k,h.t,h.start⟩

theorem prelude {P : ∀ q, Circuit (S q).d}
    (hp : Uniform parameters (fun q => (S q).d) P) :
    Uniform parameters (fun q => (S q).total) (fun q => (S q).loader.prelude (P q)) := by
  have hz : Fast (fun q => (S q).loader.Z.start) := nplus h.scratch (fast_const 9)
  have hu := Field.uniform (U:=fun q => (S q).loader.Z) h.total hz hp
  have ha := Copy.uniform (D:=fun q => (S q).loader.zcopy) h.total h.d h.w hz h.origin
  have hb := Copy.uniform (D:=fun q => (S q).loader.tcopy) h.total (nplus h.t (fast_const 2))
    h.w (fast_const 5) (nplus h.origin h.w)
  have hm : ProductWires (fun q => (S q).loader.M) :=
    product_fast h.total h.origin h.w (fun q => (S q).word)
      (fun q => by unfold Shape.total; omega)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (TMAdjoint.uniform_append hu ha) hb) hm.uniform

theorem uniform {P : ∀ q, Circuit (S q).d} (hp : Uniform parameters (fun q => (S q).d) P) :
    Uniform parameters (fun q => (S q).total) (fun q => (S q).gates (P q)) :=
  TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (h.prelude hp) (h.board.uniform (fun q => (S q).positive)))
    (TMAdjoint.uniform_dagger (h.prelude hp))

theorem inverse {P : ∀ q, Circuit (S q).d} (hp : Uniform parameters (fun q => (S q).d) P) :
    Uniform parameters (fun q => (S q).total) (fun q => dagger ((S q).gates (P q))) :=
  TMAdjoint.uniform_dagger (h.uniform hp)

end Sizes

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Shape TM
section

/-! # Computing every controlled-read and deletion wire in Definition 2.1 -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
variable {m n p : ℕ}
open PulseAddress (fdiv fmod)
variable {S : ℕ → Shape}

namespace Effective

theorem clamp {M I : ℕ → ℕ} (hm : Fast M) (hi : Fast I) :
    Fast (fun z => (SignalCopy.loc (Nat.succ_pos (M z)) (I z)).val) := by
  change Fast (fun z => min (I z) (M z))
  simp only [min_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hi.pair hm)) hi hm

theorem query (h : Effective S) :
    Fast (Select.addr (fun z => test_pos (S z).p) (fun z => (S z).query)) := by
  have hi := SignalCopy.loc_fast (fun z => test_pos (S z).p) (test_fast h.p)
  have he := h.comp TMPair.unpair.fst
  exact clamp he.raw (he.queryAt hi)

theorem forward (h : Effective S) :
    Fast (Select.addr (fun z => (S z).positive)
      (fun z => route (S z).p (S z).forward)) := by
  have hi := SignalCopy.loc_fast (fun z => (S z).positive) h.out
  have he := h.comp TMPair.unpair.fst
  exact clamp he.raw (he.forwardAt hi)

theorem reverse_val (s : Shape) (i : Fin s.memory) :
    (s.reverse i).val =
      if s.reverseAt i.val < s.out then s.reverseAt i.val else s.blank := by
  unfold Shape.reverse
  split <;> simp_all only [Shape.blankId]

theorem reverse (h : Effective S) :
    Fast (Select.addr (fun z => bank_pos (S z).raw (S z).p) (fun z => (S z).reverse)) := by
  have hi := SignalCopy.loc_fast (fun z => bank_pos (S z).raw (S z).p) h.memory
  have he := h.comp TMPair.unpair.fst
  have hu := he.reverseAt hi
  unfold Select.addr
  simp only [reverse_val]
  exact A2TM.choose (nat_lt.comp (hu.pair he.out)) hu he.blank

theorem ctl_val (s : Shape) (i : Fin s.out) :
    (enable s.raw s.p s.always i).val =
      if i.val < s.a+(s.p+1) then s.raw+1 else inputs s.raw+(s.p+1) := by
  unfold enable Shape.always ctl
  by_cases h : i.val < s.a+(s.p+1)
  · rw [if_pos h,if_pos (decide_eq_true h)]
    rfl
  rw [if_neg h,if_neg (by simp only [decide_eq_true_eq,h,not_false_eq_true])]
  rfl

theorem control (h : Effective S) :
    Fast (Select.addr (fun z => (S z).positive)
      (fun z => enable (S z).raw (S z).p (S z).always)) := by
  have hi := SignalCopy.loc_fast (fun z => (S z).positive) h.out
  have he := h.comp TMPair.unpair.fst
  have hw := fadd he.p (fast_const 1)
  unfold Select.addr
  simp only [ctl_val]
  exact A2TM.choose (nat_lt.comp (hi.pair (fadd he.a hw))) (fadd he.raw (fast_const 1))
    (fadd (inputs_fast he.raw) hw)

theorem printer (h : Effective S) :
    Generation.Uniform parameters _ (fun z => (S z).circuit) :=
  uniform (fun z => (S z).positive) h.raw h.out h.p (fadd h.t (fast_const 1))
    h.query h.control h.forward h.reverse

end Effective
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Packed
section

/-! Consecutive signed words and explicit, reversible binary index maps for the matrix input and output. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input)
open BitCircuit (code)
open ShearGatesWords (Block)
open NandCompiler (join zeros left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}

def bit : Bool ≃ Fin 2 where
  toFun := digit
  invFun i := decide (i=1)
  left_inv i := by cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def componentOrder (b : ℕ) : Board.Site b ≃ Fin (2*(b*b)) :=
  (Equiv.prodCongr bit finProdFinEquiv).trans finProdFinEquiv

def signalOrder (r : ℕ) : Bool × Board.Site r ≃ Fin (2*(2*(r*r))) :=
  (Equiv.prodCongr bit (componentOrder r)).trans finProdFinEquiv

def flatten (x : Fin m → BitVec k) : Bits (m*k) :=
  fun j => let p := finProdFinEquiv.symm j; (x p.1).getLsbD p.2.val

theorem flatten_at (x : Fin m → BitVec k) (i : Fin m) (j : Fin k) :
    flatten x (finProdFinEquiv (i,j)) = (x i).getLsbD j.val := by
  simp only [flatten,Equiv.symm_apply_apply]

def readPair (x : Block b w) (p : Board.Site b) :=
  if p.1 then x.2 p.2.1 p.2.2 else x.1 p.2.1 p.2.2

def matrix (x : Block b w) : Bits (result b w) :=
  flatten (fun i => readPair x ((componentOrder b).symm i))

theorem matrix_at (x : Block b w) (p : Board.Site b) (j : Fin w) :
    matrix x (finProdFinEquiv (component b p.1 p.2.1 p.2.2,j)) = (readPair x p).getLsbD j.val := by
  rw [matrix,flatten_at,show component b p.1 p.2.1 p.2.2 = componentOrder b p from rfl,
    Equiv.symm_apply_apply]

def controls (x : Input r k τ) : Bits (2*(2*(r*r))*k) :=
  flatten (fun i => let p := (signalOrder r).symm i; Board.coord x p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem controls_at (x : Input r k τ) (arr im : Bool) (i j : Fin r) (t : Fin k) :
    controls x (finProdFinEquiv (signal r arr im i j,t)) =
      (Board.coord x arr im i j).getLsbD t.val := by
  rw [controls,flatten_at,show signal r arr im i j = signalOrder r (arr,im,i,j) from rfl]
  simp only [Equiv.symm_apply_apply]

def inlet (x : Input r k τ) : Bits (source r k τ) :=
  join (join (switches x) (code x.1.2.2.2.2.2)) (controls x)

def outgoing (x : Input r k τ) (z : ℤ) (b w : ℕ) : Bits (result b w) :=
  flatten (fun i => Board.word ((componentOrder b).symm i) x z w)

theorem outgoing_at (x : Input r k τ) (z : ℤ) (p : Board.Site b) (j : Fin w) :
    outgoing x z b w (finProdFinEquiv (component b p.1 p.2.1 p.2.2,j)) =
      (Board.word p x z w).getLsbD j.val := by
  rw [outgoing,flatten_at,show component b p.1 p.2.1 p.2.2 = componentOrder b p from rfl,
    Equiv.symm_apply_apply]

theorem outgoing_matrix (x : Input r k τ) (z : ℤ) (b f : ℕ) :
    outgoing x z b (f+τ+3) = matrix (Arithmetic.output b f z x) := by
  unfold outgoing matrix
  congr 1
  funext i
  generalize (componentOrder b).symm i = p
  rcases p with ⟨im,i,j⟩
  cases im <;> rfl

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Order
section

/-! # Relating the physical register order to the paper's raw and loaded row types

The arbitrary equivalence used for function encodings occurs only on
the interpretation side. The generated gate addresses use row-major
letter offsets, regardless of this equivalence. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
def combine (e : Fin m ≃ Fin n) (f : Fin a ≃ Fin b) : Fin (m+a) ≃ Fin (n+b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans finSumFinEquiv)

theorem join_order (e : Fin m ≃ Fin n) (f : Fin a ≃ Fin b) (x : Bits n) (y : Bits b) :
    join x y ∘ combine e f = join (x ∘ e) (y ∘ f) := by
  apply bits_ext
  · intro i
    have he : combine e f (left m a i) = left n b (e i) := by
      rw [combine,left,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,he,join_left,join_left]
    rfl
  intro i
  have he : combine e f (right m a i) = right n b (f i) := by
    rw [combine,right,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [Function.comp_apply,he,join_right,join_right]
  rfl

theorem pair_order {A B : Type} [BitCircuit.Encoding A] [BitCircuit.Encoding B]
    (e : Fin m ≃ Fin (width A)) (f : Fin n ≃ Fin (width B)) (x : A) (y : B) :
    code (x,y) ∘ combine e f = join (code x ∘ e) (code y ∘ f) := by
  rw [GridFlagAux.code_pair]
  exact join_order _ _ _ _

def shape (K d u r b κ τ : ℕ) : Shape :=
  ⟨width (Input r κ τ),Nat.clog 2 d,Nat.clog 2 u,b^2,
    Nat.clog 2 (K+b^2+1),Nat.clog 2 (b^2+1),Nat.clog 2 b⟩

abbrev Order (r κ τ : ℕ) := Equiv.Perm (Fin (width (Input r κ τ)))

def rawOrder (K d u b : ℕ) (e : Order r κ τ) :
    Fin (shape K d u r b κ τ).raw ≃ Fin (width (Raw d u r b κ τ)) :=
  combine e (combine (Equiv.refl _) (Field.order (b^2) u))

def loadOrder (b : ℕ) (e : Order r κ τ) :
    Fin (shape K d u r b κ τ).load ≃ Fin (width (Load r b κ τ)) :=
  combine e (combine (Equiv.refl _) (Field.order (b^2) b))

def outOrder (K d u b : ℕ) (e : Order r κ τ) :
    Fin (shape K d u r b κ τ).out ≃ Fin (width (Out K r b κ τ)) :=
  combine e (combine (Equiv.refl _) (loadOrder (K:=K) (d:=d) (u:=u) b e))

def rawState (K d u b : ℕ) (e : Order r κ τ) := PulseRoutePlace.transport (rawOrder K d u b e).symm
def outState (K d u b : ℕ) (e : Order r κ τ) := PulseRoutePlace.transport (outOrder K d u b e).symm

theorem input_size (K d u r b κ τ : ℕ) :
    (shape K d u r b κ τ).raw = width (Raw d u r b κ τ) := by
  rw [PulseGrid.raw_row_width]
  simp only [shape,Shape.raw,PulseGrid.packet_width]

theorem output_size (K d u r b κ τ : ℕ) :
    (shape K d u r b κ τ).out = width (Out K r b κ τ) := by
  rw [PulseGrid.out_width]
  simp only [shape,Shape.out,Shape.load,PulseGrid.packet_width]

theorem price (K d u r b κ τ : ℕ) :
    (shape K d u r b κ τ).circuit.length ≤ PulseSlot.price K d u r b κ τ := by
  let S := shape K d u r b κ τ
  apply S.length.trans
  rw [input_size,output_size,PulseSlot.price,PulseSlot.enter,PulseSlot.testCost,
    PulseGrid.out_width,PulseGrid.load_width]
  dsimp only [S,shape]
  omega

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix State
section

/-! Exact positions of the five header bits, the signed clock, all four signal arrays and two result arrays in padded computational basis states. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input)
open BitCircuit (code)
open ShearGatesWords (Block)
open NandCompiler (join zeros left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}

namespace Shape
variable (S : Shape)

abbrev dst := result S.b S.w
abbrev port := S.start + (S.dst + S.pad)

theorem fits : S.port ≤ S.total := by
  change S.start + (result S.b S.w + S.pad) ≤ S.total
  unfold total origin scratch
  omega

theorem front : S.start+S.pad ≤ S.total :=
  (Nat.add_le_add_left (Nat.le_add_left S.pad S.dst) S.start).trans S.fits

def state (x : Input S.r S.k S.τ) (y : Bits S.dst) (v : Bits S.pad) : Bits S.total :=
  fun i => if h : i.val < S.port then join (inlet x) (join y v) ⟨i,h⟩ else false

variable (x : Input S.r S.k S.τ) (y : Bits S.dst) (v : Bits S.pad)

theorem readIn (j : Fin S.start) (i : Fin S.total) (hi : i.val = j.val) :
    S.state x y v i = inlet x j := by
  have hm : i.val < S.port := by unfold port; omega
  have he : (⟨i.val,hm⟩ : Fin S.port) = left S.start (S.dst+S.pad) j := Fin.ext hi
  rw [state,dif_pos hm]
  erw [he]
  exact join_left _ _ _

theorem readOut (j : Fin S.dst) (i : Fin S.total) (hi : i.val = S.start+j.val) :
    S.state x y v i = y j := by
  have hm : i.val < S.port := by unfold port; omega
  have he : (⟨i.val,hm⟩ : Fin S.port) =
      right S.start (S.dst+S.pad) (left S.dst S.pad j) := Fin.ext hi
  rw [state,dif_pos hm]
  erw [he]
  exact (join_right _ _ _).trans (join_left _ _ _)

theorem readTail (j : Fin S.pad) (i : Fin S.total) (hi : i.val = S.start+(S.dst+j.val)) :
    S.state x y v i = v j := by
  have hm : i.val < S.port := by unfold port; omega
  have he : (⟨i.val,hm⟩ : Fin S.port) =
      right S.start (S.dst+S.pad) (right S.dst S.pad j) := Fin.ext hi
  rw [state,dif_pos hm]
  erw [he]
  exact (join_right _ _ _).trans (join_right _ _ _)

theorem ready : S.loader.Inputs (S.state x y v) x := by
  let u := 2*(2*(S.r*S.r))*S.k
  constructor
  · intro j i hi
    have h := S.readIn x y v (left (dataStart S.τ) u (left 5 (S.τ+2) j)) i hi
    exact h.trans ((join_left _ _ _).trans (join_left _ _ _))
  · intro i hi ht
    change 5 ≤ i.val at hi
    change i.val < 5+(S.τ+2) at ht
    let j : Fin (S.τ+2) := ⟨i.val-5,by omega⟩
    have h := S.readIn x y v (left (dataStart S.τ) u (right 5 (S.τ+2) j)) i
      (by change i.val = 5+(i.val-5); omega)
    exact h.trans ((join_left _ _ _).trans (join_right _ _ _))
  · intro a e l m i hi ht
    let p := signal S.r a e l m
    let o := dataStart S.τ + p.val*S.k
    change o ≤ i.val at hi
    change i.val < o+S.k at ht
    let j : Fin S.k := ⟨i.val-o,by omega⟩
    have h := S.readIn x y v (right (dataStart S.τ) u (finProdFinEquiv (p,j))) i
      (by change i.val = dataStart S.τ + (i.val-o+S.k*p.val)
          rw [Nat.mul_comm S.k]
          unfold o at *
          omega)
    exact h.trans ((join_right _ _ _).trans (controls_at x a e l m j))
  · intro i hi
    change S.scratch ≤ i.val at hi
    rw [state,dif_neg (by unfold scratch at hi; unfold port dst; omega)]

theorem values (f : Board.Site S.b → BitVec S.w)
    (hf : ∀ p : Board.Site S.b, ∀ j : Fin S.w,
      y (finProdFinEquiv (component S.b p.1 p.2.1 p.2.2,j)) = (f p).getLsbD j.val) :
    S.board.Values (S.state x y v) f := by
  intro p i hi ht
  let a := component S.b p.1 p.2.1 p.2.2
  let o := S.start+a.val*S.w
  change o ≤ i.val at hi
  change i.val < o+S.w at ht
  let j : Fin S.w := ⟨i.val-o,by omega⟩
  have h := S.readOut x y v (finProdFinEquiv (a,j)) i
    (by change i.val = S.start + (i.val-o+S.w*a.val)
        rw [Nat.mul_comm S.w]
        unfold o at *
        omega)
  exact h.trans (hf p j)

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Represent
section

/-! # Exact contents of compacted rows, including the overflow packet -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}

variable (x : Row K d r κ τ) (e : Order r κ τ)

def values (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) := fun i => (x.digits b hu hp i).val

theorem values_eq (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    values x b hu hp = values x b hr (by omega) := by
  funext i
  rw [values,values,Row.digits_val,Row.digits_val]

theorem values_zero (hu : 2*r ≤ u) (hp : 0 < u) (hk : b^2 < x.n) :
    ∀ i, values x b hu hp i = 0 := by
  intro i
  rw [values,Row.digits_val,dif_neg (by omega)]

theorem source_order (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    code (x.src b hu hp) ∘ rawOrder K d u b e =
      (shape K d u r b κ τ).source (code x.control ∘ e) x.n (values x b hu hp) := by
  erw [Row.src,rawOrder,pair_order,pair_order,Field.ordered]
  simp only [← Field.label_fin]
  rfl

theorem load_order (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    code (x.load hr hb) ∘ loadOrder (K:=K) (d:=d) (u:=u) b e =
      if decide (x.n ≤ b^2) then
        (shape K d u r b κ τ).packet (code x.control ∘ e) x.n (values x b hu hp)
      else zeros (shape K d u r b κ τ).load := by
  by_cases h : x.n ≤ b^2
  · erw [Row.load,if_neg (not_lt.mpr h),if_pos (decide_eq_true h),loadOrder,pair_order,
      pair_order,Field.ordered,Row.small_eq x h,values_eq x hu hp hr hb]
    simp only [← Field.label_fin]
    rfl
  erw [Row.load,if_pos (lt_of_not_ge h),if_neg (by simpa using h),PulseSlot.blank_code]
  rfl

theorem out_order (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    code (x.dst hr hb) ∘ outOrder K d u b e =
      (shape K d u r b κ τ).result (code x.control ∘ e) x.n (values x b hu hp)
        (decide (x.n ≤ b^2)) := by
  erw [Row.dst,outOrder,pair_order,pair_order,load_order x e hu hp hr hb]
  erw [GridFlagAux.code_pair (x.big b),← Field.label_fin]
  rfl

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Basis
section

/-! Exact gate action on arbitrary superpositions of the payload, with no residual ancillary data. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input)
open BitCircuit (code)
open ShearGatesWords (Block)
open NandCompiler (join zeros left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}

namespace Shape
variable (S : Shape)

open SmallCycleControl (tagged)
open ShuffleLift (slot_ket)
open GridFlagAux (pack_turn)
open NandCompiler (expand)

variable (x : Input S.r S.k S.τ) (y : Bits S.dst) (v : Bits S.pad)

theorem outside (y' : Bits S.dst) : S.board.Outside (S.state x y v) (S.state x y' v) := by
  intro i hi
  by_cases he : i.val < S.start
  · rw [S.readIn x y' v ⟨i.val,he⟩ i rfl,S.readIn x y v ⟨i.val,he⟩ i rfl]
  by_cases hm : i.val < S.start+S.dst
  · let j : Fin S.dst := ⟨i.val-S.start,by omega⟩
    obtain ⟨⟨a,t⟩,ha⟩ := (finProdFinEquiv : Fin (2*(S.b*S.b)) × Fin S.w ≃ Fin S.dst).surjective j
    obtain ⟨p,rfl⟩ := (componentOrder S.b).surjective a
    have hu : t.val + S.w*(componentOrder S.b p).val = i.val-S.start := congrArg Fin.val ha
    have hv := hi p
    change i.val < S.start+(componentOrder S.b p).val*S.w ∨
      S.start+(componentOrder S.b p).val*S.w+S.w ≤ i.val at hv
    rw [Nat.mul_comm S.w] at hu
    omega
  by_cases hp : i.val < S.port
  · unfold port at hp
    let j : Fin S.pad := ⟨i.val-(S.start+S.dst),by omega⟩
    have h : i.val = S.start+(S.dst+j.val) := by dsimp only [j]; omega
    rw [S.readTail x y' v j i h,S.readTail x y v j i h]
  rw [state,state,dif_neg hp,dif_neg hp]

theorem run_basis {P : Circuit S.d} {z : BitVec S.d}
    (hp : run P (ket (zeros S.d)) = ket (code z)) :
    run (S.gates P) (ket (S.state x (zeros S.dst) v)) =
      ket (S.state x (outgoing x z.toInt S.b S.w) v) := by
  apply S.loader.execute (S.ready x _ v) hp
  · exact S.values x _ v (fun _ => 0) (fun _ _ => by simp [zeros])
  · exact S.outside x _ v _
  · exact S.values x _ v _ (fun p j => outgoing_at x z.toInt p j)

theorem pair_ket (u : Bits n) (v : Bits m) :
    tagged u (ket v) = ket (join u v) := by
  rw [tagged,slot_ket,pack_turn]
  rfl

theorem triple_ket (a : Bits n) (b : Bits m) (v : Bits d) :
    tagged a (tagged b (ket v)) = ket (join a (join b v)) := by
  rw [pair_ket b v,pair_ket a (join b v)]

theorem ket_state :
    ReachPad S.fits (tagged (inlet x) (tagged y (ket v))) = ket (S.state x y v) := by
  have h := triple_ket (n:=S.start) (inlet x) y v
  refine (congrArg (ReachPad S.fits) h).trans ?_
  rw [ReachPad_ket]
  apply congrArg ket
  funext i
  rw [state]
  by_cases hi : i.val < S.port
  · rw [dif_pos hi,dif_pos hi]
    rfl
  · rw [dif_neg hi,dif_neg hi]

theorem run_all {P : Circuit S.d} {z : BitVec S.d}
    (hp : run P (ket (zeros S.d)) = ket (code z)) (u : Space S.pad) :
    run (S.gates P) (ReachPad S.fits (tagged (inlet x) (tagged (zeros S.dst) u))) =
      ReachPad S.fits (tagged (inlet x) (tagged (outgoing x z.toInt S.b S.w) u)) := by
  have he (a : Bits S.pad) :
      run (S.gates P) (ReachPad S.fits (tagged (inlet x) (tagged (zeros S.dst) (ket a)))) =
        ReachPad S.fits (tagged (inlet x) (tagged (outgoing x z.toInt S.b S.w) (ket a))) := by
    rw [S.ket_state,S.ket_state,S.run_basis x a hp]
  unfold tagged at *
  rw [← expand u]
  simp only [map_sum,map_smul,he]

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Slice
section

/-! # The generated row converter acts on the entire packet superposition -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallCycleControl (tagged)
open PulseSlot (branch branch_packet full_ket)

theorem row_action (x : Row K d r κ τ) (e : Order r κ τ)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    let S := shape K d u r b κ τ
    run S.circuit
      (ReachPad S.fits (rawState K d u b e (ket (code (x.src b hu hp))))) =
      ReachPad (Nat.le_add_left S.out S.memory)
        (outState K d u b e (ket (code (x.dst hr hb)))) := by
  intro S
  rw [rawState,transport_ket,Equiv.symm_symm,source_order,outState,transport_ket,
    Equiv.symm_symm,out_order x e hu hp hr hb]
  have hw (i) : values x b hu hp i < 2^S.u :=
    (x.digits b hu hp i).isLt.trans_le (Nat.le_pow_clog (by decide) u)
  have hv (i) : values x b hu hp i < 2^S.v := by
    rw [values_eq x hu hp hr hb]
    exact (x.digits b hr (by omega) i).isLt.trans_le (Nat.le_pow_clog (by decide) b)
  have hl : K+b^2+1 ≤ 2^S.p := Nat.le_pow_clog (by decide) _
  exact S.action _ x.n (values x b hu hp) (by change b^2+1 ≤ _; omega)
    (x.hd.trans_le (Nat.le_pow_clog (by decide) d)) (by have h := x.hn; omega)
    hw hv (values_zero x hu hp)

theorem expansion (x : Slice K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    ∑ z, branch b x.values x.label z • ket (code ((x.row z).dst hr hb)) =
        tagged (code x.control) (x.target hr hb) := by
  rw [Slice.target,← branch_packet]
  simp only [full_ket,Slice.row,tagged,map_sum,map_smul]

theorem prepare (x : Slice K d r κ τ) (e : Order r κ τ)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    let S := shape K d u r b κ τ
    run S.circuit (ReachPad S.fits (rawState K d u b e (x.source b hu hp))) =
      ReachPad (Nat.le_add_left S.out S.memory)
        (outState K d u b e (tagged (code x.control) (x.target hr hb))) := by
  rw [← expansion]
  simp only [Slice.source,map_sum,map_smul]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (fun v => branch b x.values x.label z • v) (row_action (x.row z) e hu hp hr hb)

theorem linear {I : Type} [Fintype I] (x : I → Slice K d r κ τ) (μ : I → ℂ)
    (e : Order r κ τ) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    let S := shape K d u r b κ τ
    let v := ReachPad S.fits (rawState K d u b e (∑ i, μ i • (x i).source b hu hp))
    let y := ReachPad (Nat.le_add_left S.out S.memory)
      (outState K d u b e (∑ i, μ i • tagged (code (x i).control) ((x i).target hr hb)))
    run S.circuit v = y ∧ run (dagger S.circuit) y = v := by
  intro S v y
  have h : run S.circuit v = y := by
    simp only [v,y,map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => μ i • z) (prepare (x i) e hu hp hr hb)
  refine ⟨h,?_⟩
  rw [← h,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Program
section

/-! Shift the arbitrary input payload exactly once before writing the matrix, then execute the same gate list as the uniform TM printer. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input)
open BitCircuit (code)
open ShearGatesWords (Block)
open NandCompiler (join zeros left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}

namespace Shape
variable (S : Shape)

open SmallCycleControl (tagged)
open SmallUniform (uniform_shift)
open Control (place place_length)
open TMAdjoint (uniform_append uniform_dagger)

theorem dst_pos : 0 < S.dst := by
  have hr := S.positive
  have hb := S.size
  have hw := S.word
  have : 0 < S.b := by omega
  unfold dst result
  positivity

def gap : Field S.total (S.dst+S.pad) := ⟨S.start,S.fits⟩

def room := S.gap.atField (dagger (SmallUniform.shift S.dst S.pad))
def program (P : Circuit S.d) := S.room ++ S.gates P

theorem room_length : S.room.length = S.pad := by
  rw [room,Field.length,dagger_cost,SmallUniform.shift,SmallUniform.pull_length S.dst_pos]

theorem program_length (P : Circuit S.d) :
    (S.program P).length ≤ S.pad + Loader.charge S.r S.w P.length := by
  rw [program,List.length_append,room_length]
  exact Nat.add_le_add_left (S.length P) _

theorem move (a : Bits S.start) (u : Space S.pad) :
    run S.room (ReachPad S.front (tagged a u)) =
      ReachPad S.fits (tagged a (tagged (zeros S.dst) u)) := by
  have h : S.pad ≤ S.dst+S.pad := Nat.le_add_left _ _
  have ha : ReachPad S.front (tagged a u) =
      ReachPad S.fits (tagged a (ReachPad h u)) := by
    rw [← ReachPad_comp (Nat.add_le_add_left h S.start) S.fits]
    exact congrArg (ReachPad S.fits) (Reach.pad_front h a u)
  rw [ha]
  change run (place (Guard.field S.start S.fits) (dagger (SmallUniform.shift S.dst S.pad))) _ = _
  rw [Guard.on_field,run_dagger,← SmallUniform.shift_run S.dst_pos,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem compute {P : Circuit S.d} {z : BitVec S.d}
    (hp : run P (ket (zeros S.d)) = ket (code z))
    (x : Input S.r S.k S.τ) (u : Space S.pad) :
    run (S.program P) (ReachPad S.front (tagged (inlet x) u)) =
      ReachPad S.fits (tagged (inlet x) (tagged (outgoing x z.toInt S.b S.w) u)) := by
  rw [program,run_append]
  exact (congrArg (run (S.gates P)) (S.move (inlet x) u)).trans (S.run_all x hp u)

variable {Q : ℕ → Shape}

theorem room_uniform (h : Sizes Q) :
    Uniform parameters (fun q => (Q q).total) (fun q => (Q q).room) :=
  Field.uniform (U:=fun q => (Q q).gap) h.total h.start
    (uniform_dagger (uniform_shift h.output h.pad (fun q => (Q q).dst_pos)))

theorem program_uniform (h : Sizes Q) {P : ∀ q, Circuit (Q q).d}
    (hp : Uniform parameters (fun q => (Q q).d) P) :
    Uniform parameters (fun q => (Q q).total) (fun q => (Q q).program (P q)) :=
  uniform_append (room_uniform h) (h.uniform hp)

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Printer
section

/-! # Explicit binary width calculation without generating unary padding -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open Hot.Actual (fast_clog)
variable {L D U R B P T : ℕ → ℕ}

theorem packet_width (hr : Fast R) (hκ : Fast P) (hτ : Fast T) :
    Fast (fun z => width (Input (R z) (P z) (T z))) := by
  simp only [PulseGrid.packet_width,sq]
  exact fadd (fadd hτ (fast_const 7)) (fmul (fast_const 4) (fmul (fmul hr hr) hκ))

theorem effective (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Effective (fun z => shape (L z) (D z) (U z) (R z) (B z) (P z) (T z)) := by
  have ht : Fast (fun z => B z ^ 2) := by simp only [sq]; exact fmul hb hb
  exact ⟨packet_width hr hκ hτ,hd,hu,ht,fast_clog.comp (fadd (fadd hk ht) (fast_const 1)),
    fast_clog.comp (fadd ht (fast_const 1)),fast_clog.comp hb⟩

theorem printer (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Generation.Uniform parameters _
      (fun z => (shape (L z) (D z) (U z) (R z) (B z) (P z) (T z)).circuit) :=
  (effective hk hd hu hr hb hκ hτ).printer

theorem setup_width (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Fast (fun z => Empty.size (D z) (U z) (R z) (B z) (P z) (T z)) := by
  refine Empty.output_size_fast (D:=D) (U:=U) (R:=R) (B:=B) (P:=P) (T:=T) ?_ hd ?_
  · simp only [Empty.front,PulseGrid.signal_width,sq]
    exact fadd (fadd hτ (fast_const 6)) (fmul (fast_const 4) (fmul (fmul hr hr) hκ))
  · simp only [Empty.Request.back_eq]
    exact fmul (fmul hb hb) hu

theorem setup_printer (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Generation.Uniform parameters _
      (fun z => Empty.gates (D z) (U z) (R z) (B z) (P z) (T z)) := by
  refine Empty.printer (D:=D) (U:=U) (R:=R) (B:=B) (P:=P) (T:=T) ?_ hd ?_
  · simp only [Empty.front,PulseGrid.signal_width,sq]
    exact fadd (fadd hτ (fast_const 6)) (fmul (fast_const 4) (fmul (fmul hr hr) hκ))
  · simp only [Empty.Request.back_eq]
    exact fmul (fmul hb hb) hu

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Request
section

/-! One paired binary integer gives the rank, tensor power, precision and padding. The result includes an untouched tensor payload of the prescribed width. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Request work key extent prepare bankWord)
open SmallCycleControl (tagged)
open OriginalAlphabet.Hot.Actual (fast_clog)
namespace Requests
variable {r b q d : ℕ} {Z : Arithmetic.Request → ℤ}

def index (r b q d : ℕ) := Nat.pair (key r q d) (b-2*r)

def rank (i : ℕ) := i.unpair.1.unpair.1.unpair.1+1
def power (i : ℕ) := i.unpair.1.unpair.1.unpair.2+1
def precision (i : ℕ) := i.unpair.1.unpair.2
def dim (i : ℕ) := 2*rank i + i.unpair.2
def widthAxis (i : ℕ) := max (2*precision i) 1

theorem parse (hr : 0 < r) (hb : 2*r ≤ b) (hq : 0 < q) (hd : 0 < d) :
    let i := index r b q d
    rank i = r ∧ dim i = b ∧ power i = q ∧ precision i = d ∧
    widthAxis i = 2*d ∧ i.unpair.1 = key r q d := by
  intro i
  simp only [i,rank,dim,power,widthAxis,precision,index,key,Nat.unpair_pair,Nat.sub_add_cancel hr,Nat.sub_add_cancel hq,
    Nat.add_sub_of_le hb,max_eq_left (show 1 ≤ 2*d by omega)]
  simp

def shape (i : ℕ) : Shape where
  r := rank i
  b := dim i
  k := widthAxis i
  w := Arithmetic.work (precision i) + ticks (precision i) + 3
  τ := ticks (precision i)
  d := extent i.unpair.1
  pad := TensorCall.InputWidth (dim i ^ 2) (dim i)
  positive := Nat.succ_pos _
  size := Nat.le_add_right _ _
  axis := (Nat.zero_lt_one.trans_le (le_max_right _ _))
  word := by omega
  scale := Nat.succ_pos _

theorem padded_fast {m : ℕ → ℕ} (hm : Fast m) :
    Fast (fun i => TensorCall.InputWidth (m i ^ 2) (m i)) := by
  change Fast (fun i => Nat.clog 2 (m i^2+1) + Fintype.card (Fin (m i^2)) * Nat.clog 2 (m i))
  simp only [Fintype.card_fin,pow_two]
  have h := nprod hm hm
  exact nplus (fast_clog.comp (succ_fast.comp h)) (nprod h (fast_clog.comp hm))

theorem sizes : Sizes shape := by
  have hi := TMPair.unpair
  have ha := TMPair.unpair.comp hi.fst
  have hr : Fast rank := succ_fast.comp (TMPair.unpair.comp ha.fst).fst
  have hd : Fast precision := ha.snd
  have hb : Fast dim := nplus (nprod (fast_const 2) hr) hi.snd
  have hk := nprod (fast_const 2) hd
  have hτ := nplus hk (fast_const 4)
  have hw := nplus (nprod (fast_const 5) hd) (fast_const 1)
  exact ⟨hr,hb,max_fast hk (fast_const 1),nplus (nplus hw hτ) (fast_const 3),
    hτ,nplus hw (fast_const 3),padded_fast hb⟩

def loader (Z : Arithmetic.Request → ℤ) (i : ℕ) : Circuit (shape i).total :=
  (shape i).program (prepare Z i.unpair.1)

theorem uniform (hz : Fast Z) :
    Uniform parameters (fun i => (shape i).total) (loader Z) :=
  Shape.program_uniform sizes
    (uniform_reindex (Arithmetic.prepare_uniform hz) TMPair.unpair.fst)

theorem inverse (hz : Fast Z) :
    Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) :=
  TMAdjoint.uniform_dagger (uniform hz)

end Requests

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Flag
section

/-! # The empty-row test preserves both the chosen matrix order and the ordered letters -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open FourierSchur.OriginalAlphabet.Empty
  (front back one nbits room total before after zero_action bits_action)
open RoutingCircuit (toBits toBits_val)
open PulseSlot (Port Signals supply)

theorem flag {s n w : ℕ} (x : Bits (front r κ τ)) (y : Fin d) (z : Bits (back b u))
    (hs : s = before d u r b κ τ) (hn : n = nbits d) (hw : w = after d u b)
    (hi : width (Port d u r b κ τ) ≤ total s n w)
    (ho : 1+width (Port d u r b κ τ) ≤ total s n w) :
    let v := join x (join (code y) z)
    run (Empty.circuit s n w) (ReachPad hi (ket v)) =
      ReachPad ho (ket (join (one (decide (y.val = 0))) v)) := by
  intro v
  by_cases h : Nat.clog 2 d = 0
  · simp only [before,after,nbits,h,if_true,Nat.zero_sub] at hs hn hw
    subst s n w
    have hd := Nat.le_pow_clog (by decide : 1 < 2) d
    rw [h,pow_zero] at hd
    rw [show y.val = 0 by omega]
    exact zero_action v hi ho
  simp only [before,after,if_neg h] at hs hw
  subst s n w
  have hm : Nat.clog 2 d = nbits d+1 := (Nat.sub_add_cancel (by omega)).symm
  have e := bits_action (n:=nbits d) hm x z (toBits y) hi ho
  simp only [toBits_val] at e
  exact e

theorem flag_order {t : ℕ} (x : Bits (front r κ τ)) (y : Fin d) (z : Bits t)
    (ht : t = back b u)
    (hi : front r κ τ + (Nat.clog 2 d+t) ≤ Empty.size d u r b κ τ)
    (ho : 1+(front r κ τ + (Nat.clog 2 d+t)) ≤ Empty.size d u r b κ τ) :
    let v := join x (join (code y) z)
    run (Empty.gates d u r b κ τ) (ReachPad hi (ket v)) =
      ReachPad ho (ket (join (one (decide (y.val = 0))) v)) := by
  subst t
  exact flag x y z rfl rfl rfl _ _

abbrev Axes (r κ : ℕ) := Equiv.Perm (Fin (Fan.bytes r κ))

def controlOrder (τ : ℕ) (e : Axes r κ) : Order r κ τ := combine (Equiv.refl _) e

abbrev pre (d u r b κ τ : ℕ) := front r κ τ + (Nat.clog 2 d + b^2 * Nat.clog 2 u)

def portOrder (d u b τ : ℕ) (e : Axes r κ) :
    Fin (pre d u r b κ τ) ≃ Fin (width (Port d u r b κ τ)) :=
  combine (combine (Equiv.refl _) e) (combine (Equiv.refl _) (Field.order (b^2) u))

def portState (d u b τ : ℕ) (e : Axes r κ) :=
  PulseRoutePlace.transport (portOrder d u b τ e).symm

theorem pre_size (d u r b κ τ : ℕ) : pre d u r b κ τ = width (Port d u r b κ τ) := by
  rw [pre,Empty.width_in,Empty.Request.back_eq,sq]

theorem pre_fits (d u r b κ τ : ℕ) : pre d u r b κ τ ≤ Empty.size d u r b κ τ := by
  rw [pre_size]
  exact Empty.input _ _ _ _ _ _

theorem raw_fits (K d u r b κ τ : ℕ) : (shape K d u r b κ τ).raw ≤ Empty.size d u r b κ τ := by
  rw [input_size]
  exact Empty.output _ _ _ _ _ _

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Cost
section

/-! The actual physical program fits the previous stage budget, including the initial shift and the final cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Request work key extent prepare bankWord)
open SmallCycleControl (tagged)
open OriginalAlphabet.Hot.Actual (fast_clog)
namespace Requests
variable {r b q d : ℕ} {Z : Arithmetic.Request → ℤ}

theorem per_matrix (w k : ℕ) :
    2*(w+2*w+(w+1)*(42*w))+4*Board.wordCost w ≤
      192*(40*Arithmetic.unit k w+40*Arithmetic.unit k w) := by
  unfold Board.wordCost Slot.unitCost Arithmetic.unit IntegerGates.wordCost
  ring_nf
  omega

theorem charge (hr : 0 < r) (hb : 2*r ≤ b) {u τ : ℕ} (hd : d ≤ u+τ+3) (k : ℕ) :
    Loader.charge r (u+τ+3) d ≤ 192*Arithmetic.budget b k τ u := by
  let w := u+τ+3
  let a := 2*(w+2*w+(w+1)*(42*w))
  have h₁ : 2*(d+2*w+(w+1)*(42*w)) ≤ b^2*a := by
    apply Nat.le_trans (m:=a)
    · dsimp only [a,w]
      omega
    exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have h₂ : 4*(r*r)*Board.wordCost w ≤ 4*b^2*Board.wordCost w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)))
  apply (Nat.add_le_add h₁ h₂).trans
  rw [show b^2*a+4*b^2*Board.wordCost w =
      b^2*(a+4*Board.wordCost w) by ring]
  exact (Nat.mul_le_mul_left (b^2) (per_matrix w k)).trans_eq
    (by unfold Arithmetic.budget w; ring)

theorem program_cost (hr : 0 < r) (hb : 2*r ≤ b) {u τ : ℕ} (hd : d ≤ u+τ+3) (k : ℕ) :
    TensorCall.InputWidth (b^2) b + Loader.charge r (u+τ+3) d ≤
      Arithmetic.stageLoad r b k τ u := by
  have h := charge hr hb hd k
  unfold Arithmetic.stageLoad Arithmetic.loadCost
  omega

theorem scaled (i : ℕ) :
    (shape i).d = Arithmetic.work (precision i) + 3 := rfl

theorem cost (Z : Arithmetic.Request → ℤ) (i : ℕ) :
    (loader Z i).length ≤
      Arithmetic.stageLoad (rank i) (dim i) (widthAxis i) (ticks (precision i))
        (Arithmetic.work (precision i)) := by
  have h := (shape i).program_length (prepare Z i.unpair.1)
  erw [Arithmetic.prepare_length Z i.unpair.1] at h
  exact h.trans (program_cost (shape i).positive (shape i).size
    (u:=Arithmetic.work (precision i)) (τ:=ticks (precision i))
    (d:=(shape i).d) (by rw [scaled]; omega) _)

end Requests

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Supply
section

/-! # Computation of the empty flag in the same wire order as the packet loader -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open PulseSlot (Port Signals supply)
open FourierSchur.OriginalAlphabet.Empty (front back one Same)

theorem one_more (d u r b κ τ : ℕ) :
    1+pre d u r b κ τ ≤ Empty.size d u r b κ τ := by
  rw [pre_size,← Empty.width_out]
  exact Empty.output _ _ _ _ _ _

theorem ordered_flag (K : ℕ) (e : Axes r κ) (x : Port d u r b κ τ) :
    run (Empty.gates d u r b κ τ)
      (ReachPad (pre_fits d u r b κ τ) (portState d u b τ e (ket (code x)))) =
    ReachPad (raw_fits K d u r b κ τ)
      (rawState K d u b (controlOrder τ e) (ket (code (supply x)))) := by
  rcases x with ⟨⟨h,a⟩,y,z⟩
  have ht : b^2*Nat.clog 2 u = back b u := by rw [Empty.Request.back_eq,sq]
  have g := flag_order (r:=r) (κ:=κ) (τ:=τ)
    (join (code h) (code a ∘ e)) y (code z ∘ Field.order (b^2) u)
    ht (pre_fits d u r b κ τ) (one_more d u r b κ τ)
  rw [portState,rawState,transport_ket,transport_ket,Equiv.symm_symm,Equiv.symm_symm]
  erw [portOrder,pair_order,pair_order,pair_order,supply,rawOrder,pair_order,
    controlOrder,pair_order,pair_order,GridFlagAux.code_pair (decide (y.val = 0))]
  refine Eq.trans g ?_
  exact (Same.regroup (one (decide (y.val = 0))) (code h) (code a ∘ e)
    (join (code y) (code z ∘ Field.order (b^2) u))).pad (one_more d u r b κ τ)
    (raw_fits K d u r b κ τ)

theorem setup (x : Slice K d r κ τ) (hx : x.actual) (e : Axes r κ) (b : ℕ)
    (hu : 2*r ≤ u) (hp : 0 < u) :
    run (Empty.gates d u r b κ τ)
      (ReachPad (pre_fits d u r b κ τ) (portState d u b τ e (x.start b hu hp))) =
    ReachPad (raw_fits K d u r b κ τ)
      (rawState K d u b (controlOrder τ e) (x.source b hu hp)) := by
  simp only [Slice.start,Slice.source,map_sum,map_smul,ordered_flag K e,Slice.supplied x hx]

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Actual
section

/-! The two binary machines print the exact reversible circuit and its dagger, with one shared choice of the effective coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Request work key extent prepare bankWord)
open SmallCycleControl (tagged)
open OriginalAlphabet.Hot.Actual (fast_clog)
namespace Requests
variable {r b q d : ℕ} {Z : Arithmetic.Request → ℤ}

abbrev domain (i : ℕ) := Arithmetic.Input (shape i).r (shape i).k (shape i).τ
abbrev payload (i : ℕ) := (shape i).pad

def contents (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) :=
  Arithmetic.output (dim i) (Arithmetic.work (precision i)) (bankWord Z i.unpair.1).toInt x

def src (i : ℕ) (x : domain i) (u : Space (payload i)) :=
  ReachPad (shape i).front (tagged (inlet x) u)

def encoded (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) : Bits (shape i).dst :=
  matrix (contents Z i x)

theorem encoded_eq (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) :
    outgoing x (bankWord Z i.unpair.1).toInt (shape i).b (shape i).w = encoded Z i x := by
  unfold encoded contents
  exact outgoing_matrix x (bankWord Z i.unpair.1).toInt (dim i) (Arithmetic.work (precision i))

def dst (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) (u : Space (payload i)) :=
  ReachPad (shape i).fits (tagged (inlet x) (tagged (encoded Z i x) u))

theorem recode (S : Shape) (P : Circuit S.d) (z : BitVec S.d)
    (hp : run P (ket (NandCompiler.zeros S.d)) = ket (BitCircuit.code z))
    (x : Arithmetic.Input S.r S.k S.τ) (u : Space S.pad) (y : Bits S.dst)
    (he : outgoing x z.toInt S.b S.w = y) :
    run (S.program P) (ReachPad S.front (tagged (inlet x) u)) =
      ReachPad S.fits (tagged (inlet x) (tagged y u)) := by
  subst y
  exact S.compute hp x u

abbrev program (Z : Arithmetic.Request → ℤ) (i : ℕ) : Circuit (shape i).d :=
  prepare Z i.unpair.1

abbrev coefficient (Z : Arithmetic.Request → ℤ) (i : ℕ) : BitVec (shape i).d :=
  bankWord Z i.unpair.1

theorem coefficient_run (Z : Arithmetic.Request → ℤ) (i : ℕ) :
    run (program Z i) (ket (NandCompiler.zeros (shape i).d)) =
      ket (BitCircuit.code (coefficient Z i)) := by
  exact (Arithmetic.prepared Z i.unpair.1).1

theorem loads (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) (u : Space (payload i)) :
    run (loader Z i) (src i x u) = dst Z i x u := by
  have he := recode (shape i) (program Z i) (coefficient Z i)
    (coefficient_run Z i) x u (encoded Z i x) (encoded_eq Z i x)
  exact he

theorem unloads (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) (u : Space (payload i)) :
    run (dagger (loader Z i)) (dst Z i x u) = src i x u := by
  rw [run_dagger,← loads,LinearIsometryEquiv.symm_apply_apply]

theorem printer :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
      (∀ i, (loader Z i).length ≤
        Arithmetic.stageLoad (rank i) (dim i) (widthAxis i) (ticks (precision i))
          (Arithmetic.work (precision i))) ∧
      (∀ (i : ℕ) (x : domain i) (u : Space (payload i)),
        run (loader Z i) (src i x u) = dst Z i x u ∧
        run (dagger (loader Z i)) (dst Z i x u) = src i x u) ∧
      ∀ (r b q d : ℕ), 0 < r → 2*r ≤ b → 0 < q → 0 < d → r ≤ 2^d → q ≤ 2^d →
        let i := index r b q d
        rank i = r ∧ dim i = b ∧ power i = q ∧ precision i = d ∧ widthAxis i = 2*d ∧
        |Arithmetic.gain r q (2*d) (Arithmetic.work d) (bankWord Z i.unpair.1).toInt -
          (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹ := by
  obtain ⟨Z,hZ,_,_,hg⟩ := coefficient_plan
  refine ⟨Z,hZ,uniform hZ,inverse hZ,cost Z,
    fun i x u => ⟨loads Z i x u,unloads Z i x u⟩,?_⟩
  intro r b q d hr hb hq hd hr' hq' i
  obtain ⟨a,b',c,e,h,hk⟩ := parse hr hb hq hd
  refine ⟨a,b',c,e,h,?_⟩
  dsimp only [i]
  rw [hk]
  exact hg r q d hr hq hr' hq'

end Requests

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Loader
section

/-! # A single physical circuit implements empty-flag computation followed by row compaction -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
namespace Loader

abbrev size (K d u r b κ τ : ℕ) :=
  max (Empty.size d u r b κ τ) (shape K d u r b κ τ).wires

theorem fits₁ (K d u r b κ τ : ℕ) : Empty.size d u r b κ τ ≤ size K d u r b κ τ :=
  le_max_left _ _

theorem fits₂ (K d u r b κ τ : ℕ) : (shape K d u r b κ τ).wires ≤ size K d u r b κ τ :=
  le_max_right _ _

theorem input (K d u r b κ τ : ℕ) : pre d u r b κ τ ≤ size K d u r b κ τ :=
  (pre_fits d u r b κ τ).trans (fits₁ _ _ _ _ _ _ _)

theorem output (K d u r b κ τ : ℕ) : (shape K d u r b κ τ).out ≤ size K d u r b κ τ :=
  (Nat.le_add_left _ _).trans (fits₂ _ _ _ _ _ _ _)

def circuit (K d u r b κ τ : ℕ) : Circuit (size K d u r b κ τ) :=
  widen (fits₁ K d u r b κ τ) (Empty.gates d u r b κ τ) ++
  widen (fits₂ K d u r b κ τ) (shape K d u r b κ τ).circuit

theorem length (K d u r b κ τ : ℕ) :
    (circuit K d u r b κ τ).length ≤
      PulseSlot.overhead d u r b κ τ + PulseSlot.price K d u r b κ τ := by
  rw [circuit,List.length_append,widen_length,widen_length]
  exact Nat.add_le_add (Empty.cost _ _ _ _ _ _) (price _ _ _ _ _ _ _)

theorem cost (K d u r b κ τ : ℕ) :
    (circuit K d u r b κ τ).length + (dagger (circuit K d u r b κ τ)).length ≤
      PulseSlot.fullPrice K d u r b κ τ := by
  rw [dagger_cost,PulseSlot.fullPrice]
  have h := length K d u r b κ τ
  omega

theorem widened {a b c m : ℕ} (C : Circuit c) (h : c ≤ m)
    {x : Space a} {y : Space b} {hi : a ≤ c} {ho : b ≤ c}
    (he : run C (ReachPad hi x) = ReachPad ho y) :
    run (widen h C) (ReachPad (hi.trans h) x) = ReachPad (ho.trans h) y := by
  rw [← ReachPad_comp hi h,← ReachPad_comp ho h,widen_run,he]

theorem action (x : Slice K d r κ τ) (hx : x.actual) (e : Axes r κ)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    run (circuit K d u r b κ τ)
      (ReachPad (input K d u r b κ τ) (portState d u b τ e (x.start b hu hp))) =
      ReachPad (output K d u r b κ τ)
        (outState K d u b (controlOrder τ e) (tagged (code x.control) (x.target hr hb))) := by
  have h := widened _ (fits₁ K d u r b κ τ) (setup x hx e b hu hp)
  have g := widened _ (fits₂ K d u r b κ τ) (prepare x (controlOrder τ e) hu hp hr hb)
  rw [circuit,run_append,h]
  exact g

end Loader
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Order
section

/-! The old matrix labelling and the explicit row-major words agree entry by entry. Arbitrary finite-type orderings occur only in this interpretation. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

def halves (n : ℕ) : Bool × Fin n ≃ Fin (n+n) :=
  let h : Bool × Fin n ≃ Fin n ⊕ Fin n := {
    toFun := fun (i,j) => if i then Sum.inr j else Sum.inl j
    invFun := fun s => s.elim (fun i => (false,i)) (fun i => (true,i))
    left_inv := by rintro ⟨i,j⟩; cases i <;> rfl
    right_inv := by rintro (i|i) <;> rfl }
  h.trans finSumFinEquiv

theorem halves_read (x y : Bits n) (a : Bool) (j : Fin n) :
    join x y (halves n (a,j)) = if a then y j else x j := by
  cases a
  · exact join_left _ _ _
  · exact join_right _ _ _

abbrev Words (b w : ℕ) := Fin b → Fin b → BitVec w

def one (b w : ℕ) : (Fin b × Fin b) × Fin w ≃ Fin (width (Words b w)) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (loc (Fin b) w)).trans
    (loc (Fin b) (width (Fin b → BitVec w))))

theorem one_read (X : Words b w) (i j : Fin b) (u : Fin w) :
    code X (one b w ((i,j),u)) = (X i j).getLsbD u.val :=
  (code_loc X i (loc (Fin b) w (j,u))).trans (code_loc (X i) j u)

def pair (b w : ℕ) : Board.Site b × Fin w ≃ Fin (width (Block b w)) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (one b w)).trans
    (halves (width (Words b w))))

theorem pair_read (X : Block b w) (p : Board.Site b) (u : Fin w) :
    code X (pair b w (p,u)) = (readPair X p).getLsbD u.val := by
  rcases X with ⟨x,y⟩
  rcases p with ⟨a,i,j⟩
  rw [GridFlagAux.code_pair]
  change join (code x) (code y) (halves _ (a,one b w ((i,j),u))) = _
  rw [halves_read]
  cases a
  · exact one_read _ _ _ _
  · exact one_read _ _ _ _

def four (r k : ℕ) : (Bool × Board.Site r) × Fin k ≃ Fin (Fan.bytes r k) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (pair r k)).trans
    (halves (width (Block r k))))

theorem four_read (x : Input r k τ) (a im : Bool) (i j : Fin r) (u : Fin k) :
    code x.2 (four r k ((a,im,i,j),u)) = (Board.coord x a im i j).getLsbD u.val := by
  rw [show x.2 = (x.2.1,x.2.2) from rfl,GridFlagAux.code_pair]
  change join (code x.2.1) (code x.2.2) (halves _ (a,pair r k ((im,i,j),u))) = _
  rw [halves_read]
  cases a
  · exact pair_read x.2.1 (im,i,j) _
  · exact pair_read x.2.2 (im,i,j) _

def matrixOrder (b w : ℕ) : Fin (result b w) ≃ Fin (width (Block b w)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (componentOrder b).symm (Equiv.refl _)).trans
    (pair b w))

def signalMap (r k : ℕ) : Fin (2*(2*(r*r))*k) ≃ Fin (Fan.bytes r k) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (signalOrder r).symm (Equiv.refl _)).trans
    (four r k))

theorem matrix_read (X : Block b w) : code X ∘ matrixOrder b w = matrix X := by
  funext i
  obtain ⟨⟨j,t⟩,rfl⟩ := (finProdFinEquiv : Fin (2*(b*b)) × Fin w ≃ Fin (result b w)).surjective i
  change code X ((finProdFinEquiv.symm.trans ((Equiv.prodCongr (componentOrder b).symm
    (Equiv.refl (Fin w))).trans (pair b w))) (finProdFinEquiv (j,t))) = _
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply,matrix,flatten_at]
  exact pair_read _ _ _

theorem signal_read (x : Input r k τ) : code x.2 ∘ signalMap r k = controls x := by
  funext i
  obtain ⟨⟨j,t⟩,rfl⟩ :=
    (finProdFinEquiv : Fin (2*(2*(r*r))) × Fin k ≃ Fin (2*(2*(r*r))*k)).surjective i
  simp only [Function.comp_apply,signalMap,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,controls,flatten_at]
  exact four_read x _ _ _ _ _

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Loader TM
section

/-! # Binary generation of the combined row circuit and its exact inverse -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)

open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
namespace Loader
variable {L D U R B P T : ℕ → ℕ}

theorem size_fast (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Fast (fun z => size (L z) (D z) (U z) (R z) (B z) (P z) (T z)) := by
  have h := setup_width hd hu hr hb hκ hτ
  have g := (effective hk hd hu hr hb hκ hτ).wires
  unfold size
  simp only [max_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (h.pair g)) g h

theorem uniform (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Generation.Uniform parameters _
      (fun z => circuit (L z) (D z) (U z) (R z) (B z) (P z) (T z)) := by
  have hm := size_fast hk hd hu hr hb hκ hτ
  have h₁ := setup_printer hd hu hr hb hκ hτ
  have h₂ := printer hk hd hu hr hb hκ hτ
  exact TMAdjoint.uniform_append
    (widen_uniform h₁ hm (fun z => fits₁ (L z) (D z) (U z) (R z) (B z) (P z) (T z)))
    (widen_uniform h₂ hm (fun z => fits₂ (L z) (D z) (U z) (R z) (B z) (P z) (T z)))

namespace Request
open SignalCopy.Port (pack r b κ τ)
open FourierSchur.OriginalAlphabet.Empty.Request (d u d_fast)
open Hot.Actual (fast_clog)

def key (K k m r b κ τ : ℕ) := Nat.pair K (pack k m r b κ τ 0)

def wires (z : ℕ) :=
  let x := z.unpair.2
  size z.unpair.1 (d x) (u x) (r x) (b x) (κ x) (τ x)

def gates (z : ℕ) : Circuit (wires z) :=
  let x := z.unpair.2
  circuit z.unpair.1 (d x) (u x) (r x) (b x) (κ x) (τ x)

theorem r_fast : Fast r := (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.fst).snd).fst
theorem b_fast : Fast b := (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.fst).snd).snd
theorem κ_fast : Fast κ := (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.snd).fst).fst
theorem τ_fast : Fast τ := (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.snd).fst).snd

theorem u_fast : Fast (fun x => Nat.clog 2 (u x)) := by
  simp only [u,Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact fadd (fast_clog.comp r_fast) (fast_const 1)

theorem wires_fast : Fast wires :=
  size_fast (D:=fun z => d z.unpair.2) (U:=fun z => u z.unpair.2) TMPair.unpair.fst
    (d_fast.comp TMPair.unpair.snd) (u_fast.comp TMPair.unpair.snd)
    (r_fast.comp TMPair.unpair.snd) (b_fast.comp TMPair.unpair.snd)
    (κ_fast.comp TMPair.unpair.snd) (τ_fast.comp TMPair.unpair.snd)

theorem generated : Generation.Uniform parameters wires gates :=
  uniform (D:=fun z => d z.unpair.2) (U:=fun z => u z.unpair.2) TMPair.unpair.fst
    (d_fast.comp TMPair.unpair.snd) (u_fast.comp TMPair.unpair.snd)
    (r_fast.comp TMPair.unpair.snd) (b_fast.comp TMPair.unpair.snd)
    (κ_fast.comp TMPair.unpair.snd) (τ_fast.comp TMPair.unpair.snd)

theorem generated_inverse : Generation.Uniform parameters wires (fun z => dagger (gates z)) :=
  TMAdjoint.uniform_dagger generated

end Request
end Loader
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Inlet
section

/-! Identify the explicit matrix program's inlet with the same row order used by the physical row loader. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

def Reads (v : Bits n) (i : ℕ) (a : Bool) : Prop :=
  ∀ j : Fin n, j.val=i → v j = a

theorem Reads.first {A : Type} [BitCircuit.Encoding A] (b : Bool) (x : A) :
    Reads (code (b,x)) 0 b := by
  intro i hi
  have he : i = left 1 (width A) 0 := Fin.ext hi
  rw [GridFlagAux.code_pair,he]
  exact join_left _ _ _

theorem Reads.snd {A : Type} [BitCircuit.Encoding A] {a : Bool} {x : A} {i : ℕ}
    (h : Reads (code x) i a) (b : Bool) : Reads (code (b,x)) (1+i) a := by
  intro j hj
  have ht : j.val < 1+width A := j.isLt
  let k : Fin (width A) := ⟨i,by omega⟩
  have he : j = right 1 (width A) k := Fin.ext hj
  rw [GridFlagAux.code_pair,he]
  exact (join_right _ _ _).trans (h k rfl)

theorem paramWidth (τ : ℕ) : dataStart τ = width (Params τ) := by
  change 5+(τ+2) = 1+(1+(1+(1+(1+(τ+2)))))
  omega

theorem controlsWidth (r k : ℕ) : 2*(2*(r*r))*k = Fan.bytes r k := by
  rw [Fan.bytes_eq]
  ring

theorem size (r k τ : ℕ) : source r k τ = width (Input r k τ) :=
  congrArg₂ (·+·) (paramWidth τ) (controlsWidth r k)

theorem header_read (x : Input r k τ) :
    code x.1 ∘ finCongr (paramWidth τ) = join (switches x) (code x.1.2.2.2.2.2) := by
  rcases x with ⟨⟨a,b,c,d,e,v⟩,y⟩
  apply bits_ext
  · intro j
    erw [Function.comp_apply,join_left]
    fin_cases j
    · exact Reads.first a (b,c,d,e,v) _ rfl
    · exact (Reads.first b (c,d,e,v)).snd a _ rfl
    · exact ((Reads.first c (d,e,v)).snd b).snd a _ rfl
    · exact (((Reads.first d (e,v)).snd c).snd b).snd a _ rfl
    · exact ((((Reads.first e v).snd d).snd c).snd b).snd a _ rfl
  · intro j
    erw [Function.comp_apply,join_right]
    have h : Reads (code v) j.val (code v j) := fun i hi => congrArg (code v) (Fin.ext hi)
    apply (((((h.snd e).snd d).snd c).snd b).snd a)
    change 5+j.val = _
    omega

def all (r k τ : ℕ) : Fin (source r k τ) ≃ Fin (width (Input r k τ)) :=
  RowMove.combine (finCongr (paramWidth τ)) (signalMap r k)

theorem input_read (x : Input r k τ) : code x ∘ all r k τ = inlet x := by
  have h := RowMove.pair_order (finCongr (paramWidth τ)) (signalMap r k) x.1 x.2
  rw [header_read x,signal_read x] at h
  exact h

def axes (r k : ℕ) : RowMove.Axes r k :=
  (finCongr (controlsWidth r k).symm).trans (signalMap r k)

theorem order_eq (r k τ : ℕ) :
    (finCongr (size r k τ)).trans (RowMove.controlOrder τ (axes r k)) = all r k τ := by
  ext i
  obtain ⟨u,rfl⟩ := (finSumFinEquiv :
    Fin (dataStart τ) ⊕ Fin (2*(2*(r*r))*k) ≃ Fin (source r k τ)).surjective i
  cases u with
  | inl j =>
    have he : finCongr (size r k τ) (finSumFinEquiv (.inl j)) =
        finSumFinEquiv (.inl (finCongr (paramWidth τ) j) :
          Fin (width (Params τ)) ⊕ Fin (Fan.bytes r k)) := Fin.ext rfl
    erw [Equiv.trans_apply,he,RowMove.controlOrder,all,RowMove.combine,RowMove.combine,
      Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    simp
  | inr j =>
    have he : finCongr (size r k τ) (finSumFinEquiv (.inr j)) =
        finSumFinEquiv (.inr (finCongr (controlsWidth r k) j) :
          Fin (width (Params τ)) ⊕ Fin (Fan.bytes r k)) := by
      apply Fin.ext
      change dataStart τ+j.val = width (Params τ)+j.val
      rw [paramWidth]
    erw [Equiv.trans_apply,he,RowMove.controlOrder,all,RowMove.combine,RowMove.combine,
      Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    simp [axes]

theorem same_control (x : Input r k τ) :
    code x ∘ RowMove.controlOrder τ (axes r k) ∘ finCongr (size r k τ) = inlet x := by
  rw [← input_read x,← order_eq]
  rfl

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Loader Result
section

/-! # Complete generation, exact packet action and two-way price on the original parameters -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)

open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
namespace Loader

def Performs (K d u r b κ τ : ℕ) (V : Circuit (size K d u r b κ τ)) : Prop :=
  V.length + (dagger V).length ≤ PulseSlot.fullPrice K d u r b κ τ ∧
  ∀ (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (I : Type) [Fintype I] (x : I → Slice K d r κ τ),
    (∀ i, (x i).actual) → ∀ μ : I → ℂ,
    let v := ReachPad (input K d u r b κ τ)
      (portState d u b τ e (∑ i, μ i • (x i).start b hu hp))
    let y := ReachPad (output K d u r b κ τ)
      (outState K d u b (controlOrder τ e)
        (∑ i, μ i • tagged (code (x i).control) ((x i).target hr hb)))
    run V v = y ∧ run (dagger V) y = v

theorem performs (K d u r b κ τ : ℕ) : Performs K d u r b κ τ (circuit K d u r b κ τ) := by
  refine ⟨cost K d u r b κ τ,?_⟩
  intro e hu hp hr hb I inst x hx μ v y
  have h : run (circuit K d u r b κ τ) v = y := by
    simp only [v,y,map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => μ i • z)
      (action (x i) (hx i) e hu hp hr hb)
  refine ⟨h,?_⟩
  rw [← h,run_dagger,LinearIsometryEquiv.symm_apply_apply]

namespace Request
open SignalCopy.Port (pack k m r b κ τ)
open FourierSchur.OriginalAlphabet.Empty.Request (d u)
open PulseRoute (widthN)

theorem fields (K k₀ m₀ r₀ b₀ κ₀ τ₀ : ℕ) :
    let z := key K k₀ m₀ r₀ b₀ κ₀ τ₀
    let x := z.unpair.2
    (z.unpair.1,d x,u x,r x,b x,κ x,τ x) =
      (K,2^widthN (k₀+m₀),2^(Nat.clog 2 r₀+1),r₀,b₀,κ₀,τ₀) := by
  simp only [key,SignalCopy.Port.pack,d,u,k,m,r,b,κ,τ,Nat.unpair_pair]

theorem complete :
    Generation.Uniform parameters wires gates ∧
    Generation.Uniform parameters wires (fun z => dagger (gates z)) ∧
    ∀ z : ℕ, let x := z.unpair.2
    Performs z.unpair.1 (d x) (u x) (r x) (b x) (κ x) (τ x) (gates z) :=
  ⟨generated,generated_inverse,fun z => performs z.unpair.1 _ _ _ _ _ _⟩

end Request
end Loader
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Conjugate
section

/-! # A generated sandwich at the larger work width preserves the exact defect -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}

namespace Around

def circuit (A : Circuit M) (V : Circuit N) : Circuit (max M N) :=
  let T := widen (le_max_left M N) A
  T ++ widen (le_max_right M N) V ++ dagger T

theorem length (A : Circuit M) (V : Circuit N) :
    (circuit A V).length = A.length + V.length + A.length := by
  simp only [circuit,List.length_append,dagger_cost,widen_length]

theorem exact (A : Circuit M) (V : Circuit N)
    (hi : m ≤ M) (ho : n ≤ M) (h : n ≤ N) (x y : Space m) (v w : Space n)
    (hx : run A (ReachPad hi x) = ReachPad ho v)
    (hy : run A (ReachPad hi y) = ReachPad ho w) :
    ‖defect (circuit A V) (hi.trans (le_max_left M N)) x y‖ =
      ‖defect V h v w‖ := by
  have h₁ := Loader.widened A (le_max_left M N) hx
  have h₂ := Loader.widened A (le_max_left M N) hy
  let T := widen (le_max_left M N) A
  rw [defect,circuit,run_append,run_append,h₁,run_dagger]
  rw [← LinearIsometryEquiv.norm_map (run T) (_ - _),map_sub]
  dsimp only [T]
  rw [LinearIsometryEquiv.apply_symm_apply,h₂,
    ← ReachPad_comp h (le_max_right M N),← ReachPad_comp h (le_max_right M N) w,
    widen_run,← map_sub,LinearIsometry.norm_map]
  rfl

theorem uniform {m n : ℕ → ℕ} {A : ∀ z, Circuit (m z)} {V : ∀ z, Circuit (n z)}
    (hm : Fast m) (hn : Fast n) (ha : Generation.Uniform parameters _ A)
    (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _ (fun z => circuit (A z) (V z)) := by
  have h : Fast (fun z => max (m z) (n z)) := by
    simp only [max_def]
    exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hm.pair hn)) hn hm
  have h₁ := widen_uniform ha h (fun _ => le_max_left _ _)
  have h₂ := widen_uniform hv h (fun _ => le_max_right _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) (TMAdjoint.uniform_dagger h₁)

end Around
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Packet
section

/-! # Interface to a controlled packet already in little-endian physical order -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}

theorem tagged_ket (x : Bits m) (y : Bits n) : tagged x (ket y) = ket (join x y) := by
  rw [tagged,ShuffleLift.slot_ket,pack_turn]
  rfl

theorem tagged_order (e : Fin m ≃ Fin n) (f : Fin a ≃ Fin b) (x : Bits n) (y : Space b) :
    PulseRoutePlace.transport (combine e f).symm (tagged x y) =
      tagged (x ∘ e) (PulseRoutePlace.transport f.symm y) := by
  rw [← NandCompiler.expand y]
  simp only [tagged,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun v => y i • v) ?_
  change PulseRoutePlace.transport (combine e f).symm (tagged x (ket i)) =
    tagged _ (PulseRoutePlace.transport _ (ket i))
  rw [tagged_ket,transport_ket,transport_ket,Equiv.symm_symm,Equiv.symm_symm,tagged_ket,join_order]

abbrev packet (K r b κ τ : ℕ) :=
  Nat.clog 2 (K+b^2+1)+1 + (shape K 1 1 r b κ τ).load

def packetOrder (K b : ℕ) (e : Order r κ τ) :
    Fin (packet K r b κ τ) ≃ Fin (PulseCompact.totalWidth K r b κ τ) :=
  combine (Equiv.refl _) (loadOrder (K:=K) (d:=1) (u:=1) b e)

def packetState (K b : ℕ) (e : Order r κ τ) :=
  PulseRoutePlace.transport (packetOrder K b e).symm

theorem packet_eq (K d u b : ℕ) (e : Order r κ τ)
    (R : Input r κ τ) (y : Space (PulseCompact.totalWidth K r b κ τ)) :
    outState K d u b e (tagged (code R) y) =
      tagged (code R ∘ e) (packetState K b e y) :=
  tagged_order e (packetOrder K b e) (code R) y

theorem packet_defect (U : Circuit N) (h : n ≤ N) (z : Bits m) (x y : Space n) :
    ‖defect (beside m U) (Nat.add_le_add_left h m) (tagged z x) (tagged z y)‖ =
      ‖defect U h x y‖ := by
  unfold defect beside tagged
  rw [Reach.pad_front,Reach.pad_front,ShuffleLift.slot_run,← map_sub,LinearIsometry.norm_map]

theorem beside_uniform {W L : ℕ → ℕ} {U : ∀ z, Circuit (L z)}
    (hw : Fast W) (hl : Fast L) (h : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters _ (fun z => beside (W z) (U z)) := by
  have hi := fast_id (α:=ℕ × ℕ)
  exact Rewire.uniform (M:=fun z => W z+L z) h (fun z => turn (flat (W z) (L z)))
    id (SmallUniform.binary_k _) _ (fadd hw hl) (fun _ => rfl) (fun z i => W z+i)
    (fadd (hw.comp hi.fst) hi.snd) (fun _ _ => rfl)

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Transport
section

/-! Basis changes on control words, tensor ports and the entire tagged load, with the row-major words of RowMove. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

abbrev letters (b : ℕ) := InputWidth (b^2) b

theorem letters_width (b : ℕ) :
    letters b = Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b := by
  change Nat.clog 2 (b^2+1)+Fintype.card (Fin (b^2))*Nat.clog 2 b = _
  rw [Fintype.card_fin]

def direct (b : ℕ) :
    Fin (Nat.clog 2 (b^2+1)+b^2*Nat.clog 2 b) ≃ Fin (letters b) :=
  combine (Equiv.refl _) (RowMove.Field.order (b^2) b)

def letterOrder (b : ℕ) : Equiv.Perm (Fin (letters b)) :=
  (finCongr (letters_width b)).trans (direct b)

def letterState (b : ℕ) := transport (letterOrder b).symm

abbrev inSize (r k τ b : ℕ) := source r k τ + letters b
abbrev outSize (b w : ℕ) := result b w + letters b

def payloadOrder (r k τ b : ℕ) :
    Fin (inSize r k τ b) ≃ Fin (width (Input r k τ) + letters b) :=
  combine (all r k τ) (letterOrder b)

def tensorOrder (b w : ℕ) :
    Fin (outSize b w) ≃ Fin (width (Block b w) + letters b) :=
  combine (matrixOrder b w) (letterOrder b)

def payloadState (r k τ b : ℕ) := transport (payloadOrder r k τ b).symm
def tensorState (b w : ℕ) := transport (tensorOrder b w).symm

theorem payload_apply (x : Input r k τ) (v : Space (letters b)) :
    payloadState r k τ b (tagged (code x) v) = tagged (inlet x) (letterState b v) := by
  rw [payloadState,payloadOrder,RowMove.tagged_order,input_read]
  rfl

theorem tensor_apply (x : Block b w) (v : Space (letters b)) :
    tensorState b w (tagged (code x) v) = tagged (matrix x) (letterState b v) := by
  rw [tensorState,tensorOrder,RowMove.tagged_order,matrix_read]
  rfl

def bodyOrder (r k τ b : ℕ) :
    Fin (inSize r k τ b) ≃ Fin (RowMove.shape 0 1 1 r b k τ).load :=
  combine (finCongr (size r k τ)) (finCongr (letters_width b))

theorem combine_trans {j l : ℕ}
    (f : Fin n ≃ Fin m) (g : Fin a ≃ Fin b) (u : Fin m ≃ Fin j) (v : Fin b ≃ Fin l) :
    (combine f g).trans (combine u v) = combine (f.trans u) (g.trans v) := by
  apply Equiv.ext
  intro i
  obtain ⟨z,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin a ≃ Fin (n+a)).surjective i
  simp only [combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases z <;> rfl

theorem row_agrees (r k τ b : ℕ) :
    (bodyOrder r k τ b).trans
      (RowMove.loadOrder (K:=0) (d:=1) (u:=1) b (RowMove.controlOrder τ (axes r k))) =
    payloadOrder r k τ b := by
  unfold bodyOrder RowMove.loadOrder payloadOrder
  erw [combine_trans,order_eq]
  rfl

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end
