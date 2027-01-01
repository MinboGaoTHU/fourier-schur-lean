import Reference.AlphabetCircuits.Port
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.RowOperations.RowHalvingPaidAssembly

-- Digital Pulse Edge TM Matrix Outside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hs : B.Values s v) (ht : B.Values t v) : t = s := by sorry

theorem Outside.trans {B : Board n r b k w τ} {u : Bits n} (h : B.Outside s t)
    (g : B.Outside t u) : B.Outside s u := by sorry

theorem Outside.symm {B : Board n r b k w τ} (h : B.Outside s t) :
    B.Outside t s := by sorry

theorem Outside.record {B : Board n r b k w τ} (h : B.Outside s t)
    (Y : Field n j) (d : BitVec j) : B.Outside (write Y s d) (write Y t d) := by sorry

theorem Outside.early {B : Board n r b k w τ} (h : B.Outside s t)
    {i : Fin n} (hi : i.val < B.base) : t i = s i := by sorry

theorem Outside.late {B : Board n r b k w τ} (h : B.Outside s t)
    {i : Fin n} (hi : B.D.S.F.start ≤ i.val) : t i = s i := by sorry

theorem Outside.clock {B : Board n r b k w τ} (h : B.Outside s t)
    {Y : Field n j} (hy : Y.start+j ≤ B.base)
    {u : BitVec j} (hu : Holds Y s u) : Holds Y t u := by sorry

theorem Outside.scratch {B : Board n r b k w τ} (h : B.Outside s t)
    {Y : Field n j} (hy : B.D.S.F.start ≤ Y.start)
    {u : BitVec j} (hu : Holds Y s u) : Holds Y t u := by sorry

theorem Values.recordLate {B : Board n r b k w τ} (h : B.Values s v)
    {Y : Field n j} (hy : B.D.S.F.start ≤ Y.start) (u : BitVec j) : B.Values (write Y s u) v := by sorry

theorem run_to (h : B.Ready s x z) (hz : B.Values s (fun _ => 0))
    (ho : B.Outside s t) (hv : B.Values t (fun p => word p x z w)) :
    run B.device (ket s) = ket t := by sorry

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (K:=fun q => K (f q)) (W:=fun q => W (f q)) (T:=fun q => T (f q)) (fun q => P (f q)) := by sorry

theorem component_fast (hr : Fast R) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (im : Bool) :
    Fast (fun q => (component (R q) im (I q) (J q)).val) := by sorry

theorem signal_fast (hr : Fast R) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (arr im : Bool) :
    Fast (fun q => (signal (R q) arr im (I q) (J q)).val) := by sorry

theorem Schedule.picked (h : Schedule P) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (lower im : Bool) :
    PickWires (D:=fun q => (P q).D) (K:=K)
      (fun q => (P q).pick (I q) (J q) lower im) := by sorry

theorem Schedule.dest_fast (h : Schedule P) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (lower im : Bool) :
    Fast (fun q => ((P q).dest (I q) (J q) lower im).start) := by sorry

theorem Schedule.gate_uniform (h : Schedule P) (hi : Fast (fun q => (I q).val))
    (hj : Fast (fun q => (J q).val)) (lower im : Bool) :
    Uniform parameters N (fun q => (P q).gate (I q) (J q) lower im) := by sorry

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem absent (x : Bits m) : Field.get x m = false := by sorry

theorem query_ok (hk : k < 2^S.d) (v : BitVec (S.p+1)) (hv : v.toNat = k) :
    regs (S.source z k w) ∘ S.query = pins v false := by sorry

theorem forward_read (hk : k < 2^S.d) (hw : ∀ i, w i < 2^S.u) :
    take S.out (Field.get (S.source z k w)) S.forwardAt = S.result z k w true := by sorry

def masked (x : Bits S.out) (b : Bool) : Bits S.out := fun i => (S.always i || b) && x i

theorem remove (h : Bits (S.p+1)) (v : Bits S.load) (b : Bool) :
    S.masked (join z (join h v)) b = join z (join h (if b then v else zeros S.load)) := by sorry

theorem forward_ok (hk : k < 2^S.d) (hw : ∀ i, w i < 2^S.u) (b : Bool) :
    target S.always S.forward (S.source z k w) b = S.result z k w b := by sorry

end Shape
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Init
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    X.start ≤ Y.start := by sorry

theorem Holds.suffix {s : Bits n} {a : ℕ} (hz : ∀ i : Fin n, a ≤ i.val → s i = false)
    (Y : Field n k) (hy : a ≤ Y.start) : Holds Y s 0 := by sorry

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

theorem time_end : 5+(τ+2) ≤ L.B.base := by sorry

def time : Field n (τ+2) :=
  ⟨5,L.time_end.trans ((Nat.le_add_right _ _).trans L.B.fit)⟩

theorem clock_before : Before L.time L.B.D.S.Bank := by sorry

theorem flag_z : L.B.D.S.F.start ≤ L.Z.start := by sorry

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
    (h : L.Inputs s x) (ho : L.B.Outside s t) : L.Inputs t x := by sorry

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
    run (L.prelude P) (ket s) = ket (L.prepared s x z) := by sorry

end Loader

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (List.range (r*r)).map (point hr) = List.finRange (r*r) := by sorry

theorem rect_as_range (hr : 0 < r) (lower im : Bool) :
    B.rect lower im = (List.range (r*r)).flatMap (fun j =>
      B.gate (fst (point hr j)) (snd (point hr j)) lower im) := by sorry

theorem rect_nodes (lower im : Bool) : r*r ≤ (B.rect lower im).length := by sorry

theorem decomposition : B.device =
    ((B.rect false false ++ B.rect false true) ++ B.rect true false) ++ B.rect true true := by sorry

theorem tabulate {M : ℕ → ℕ} (G : ∀ q, ℕ → Circuit (N q)) (E : ∀ q, Circuit (N q))
    (hn : Fast N) (hm : Fast M)
    (eqn : ∀ q, E q = (List.range (M q)).flatMap (G q)) (hc : ∀ q, M q ≤ (E q).length)
    (hu : Uniform parameters (fun z => N z.unpair.1) (fun z => G z.unpair.1 z.unpair.2)) :
    Uniform parameters N E := by sorry

def atPoint (hr : 0 < r) (lower im : Bool) (j : ℕ) : Circuit n :=
  B.gate (fst (point hr j)) (snd (point hr j)) lower im

theorem div_eq (u : Fin (r*r)) : (fst u).val = u.val/r := by sorry

theorem mod_eq (u : Fin (r*r)) : (snd u).val = u.val%r := by sorry

theorem point_val (hr : 0 < r) (j : ℕ) : (point hr j).val = min j (r*r-1) := by sorry

theorem quotient {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q / g q) := by sorry

theorem remainder {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q % g q) := by sorry

theorem index_pair (hr : ∀ q, 0 < R q) (h : Fast R) :
    Fast (fun z : ℕ => (fst (point (hr z.unpair.1) z.unpair.2)).val) ∧
    Fast (fun z : ℕ => (snd (point (hr z.unpair.1) z.unpair.2)).val) := by sorry

theorem Schedule.item (h : Schedule P) (hr : ∀ q, 0 < R q) (lower im : Bool) :
    Uniform parameters (fun z => N z.unpair.1)
      (fun z => (P z.unpair.1).atPoint (hr z.unpair.1) lower im z.unpair.2) := by sorry

theorem Schedule.rectangle (h : Schedule P) (hr : ∀ q, 0 < R q) (lower im : Bool) :
    Uniform parameters N (fun q => (P q).rect lower im) := by sorry

theorem Schedule.uniform (h : Schedule P) (hr : ∀ q, 0 < R q) :
    Uniform parameters N (fun q => (P q).device) := by sorry

theorem Schedule.uniform_inverse (h : Schedule P) (hr : ∀ q, 0 < R q) :
    Uniform parameters N (fun q => dagger (P q).device) := by sorry

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    fresh x p i = Field.get x i.val := by sorry

namespace Shape
variable (S : Shape) (z : Bits S.a) (k : ℕ) (w : Fin S.t → ℕ) (b : Bool)

theorem flag_clear :
    Field.get (S.result z k w b) S.blank = false := by sorry

theorem input_read :
    At (Field.get (S.result z k w b)) (S.a+(S.p+1))
      (if b then S.packet z k w else zeros S.load) := by sorry

theorem kept (h₀ : b = false → ∀ i, w i = 0) :
    At (Field.get (S.result z k w b)) (S.a+(S.p+1)+S.a+S.s) (letters S.v w) := by sorry

theorem restore_read (hk : k < 2^S.p) (hw : ∀ i, w i < 2^S.v)
    (h₀ : b = false → ∀ i, w i = 0) :
    take S.raw (Field.get (S.result z k w b))
      (cut S.a (loc 0) (cut S.d (resize S.blank S.a S.p)
        (wordAddr S.blank (S.a+(S.p+1)+S.a+S.s) S.v S.u))) = S.source z k w := by sorry

theorem reverse_ok (hk : k < 2^S.p) (hw : ∀ i, w i < 2^S.v)
    (h₀ : b = false → ∀ i, w i = 0) :
    S.result z k w b ∘ S.reverse = fresh (S.source z k w) S.p := by sorry

end Shape
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    L.B.Ready (L.prepared s x z) x z.toInt := by sorry

theorem preserves (x : Input r k τ) (z : BitVec d) {v : Board.Site b → BitVec w}
    (h : L.B.Values s v) : L.B.Values (L.prepared s x z) v := by sorry

theorem execute {P : Circuit d} (h : L.Inputs s x)
    (hp : run P (ket (NandCompiler.zeros d)) = ket (code z))
    (hz : L.B.Values s (fun _ => 0)) (ho : L.B.Outside s t)
    (hv : L.B.Values t (fun p => Board.word p x z.toInt w)) :
    run (L.device P) (ket s) = ket t := by sorry

def charge (r w d : ℕ) := 2*(d + 2*w + (w+1)*(42*w)) + 4*(r*r)*Board.wordCost w

theorem length (P : Circuit d) : (L.device P).length ≤ charge r w P.length := by sorry

end Loader

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (Nat.le_add_left S.out S.memory) (ket (S.result z k w (decide (k ≤ S.t)))) := by sorry

end Shape
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ProductWires (fun q => product (hp q) (h q)) := by sorry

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
    (S.gates P).length ≤ Loader.charge S.r S.w P.length := by sorry

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem constant (ho : Fast o) : Address (fun z _ => o z) := by sorry

theorem loc_fast (ho : Fast o) : Address (fun z => loc (o z)) := by sorry

theorem cut_fast (ho : Fast o) (hf : Address f) (hg : Address g) :
    Address (fun z => cut (o z) (f z) (g z)) := by sorry

theorem resize_fast (hδ : Fast δ) (ho : Fast o) (hu : Fast u) :
    Address (fun z => resize (δ z) (o z) (u z)) := by sorry

theorem words_fast (hδ : Fast δ) (ho : Fast o) (hu : Fast u) (hv : Fast v) :
    Address (fun z => wordAddr (δ z) (o z) (u z) (v z)) := by sorry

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

theorem comp {f : ℕ → ℕ} (h : Effective S) (hf : Fast f) : Effective (fun z => S (f z)) := by sorry

theorem raw (h : Effective S) : Fast (fun z => (S z).raw) := by sorry

theorem load (h : Effective S) : Fast (fun z => (S z).load) := by sorry

theorem out (h : Effective S) : Fast (fun z => (S z).out) := by sorry

theorem memory (h : Effective S) : Fast (fun z => (S z).memory) := by sorry

theorem wires (h : Effective S) : Fast (fun z => (S z).wires) := by sorry

theorem queryAt (h : Effective S) : Address (fun z => (S z).queryAt) := by sorry

theorem loadAt (h : Effective S) : Address (fun z => (S z).loadAt) := by sorry

theorem forwardAt (h : Effective S) : Address (fun z => (S z).forwardAt) := by sorry

theorem blank (h : Effective S) : Fast (fun z => (S z).blank) := by sorry

theorem reverseAt (h : Effective S) : Address (fun z => (S z).reverseAt) := by sorry

end Effective
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem start : Fast (fun q => (S q).start) := by sorry

theorem output : Fast (fun q => result (S q).b (S q).w) := by sorry

theorem scratch : Fast (fun q => (S q).scratch) := by sorry

theorem origin : Fast (fun q => (S q).origin) := by sorry

theorem total : Fast (fun q => (S q).total) := by sorry

theorem processor : SlotWires (fun q => (S q).processor) := by sorry

theorem board : Board.Schedule (fun q => (S q).board) := by sorry

theorem prelude {P : ∀ q, Circuit (S q).d}
    (hp : Uniform parameters (fun q => (S q).d) P) :
    Uniform parameters (fun q => (S q).total) (fun q => (S q).loader.prelude (P q)) := by sorry

theorem uniform {P : ∀ q, Circuit (S q).d} (hp : Uniform parameters (fun q => (S q).d) P) :
    Uniform parameters (fun q => (S q).total) (fun q => (S q).gates (P q)) := by sorry

theorem inverse {P : ∀ q, Circuit (S q).d} (hp : Uniform parameters (fun q => (S q).d) P) :
    Uniform parameters (fun q => (S q).total) (fun q => dagger ((S q).gates (P q))) := by sorry

end Sizes

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Shape TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => (SignalCopy.loc (Nat.succ_pos (M z)) (I z)).val) := by sorry

theorem query (h : Effective S) :
    Fast (Select.addr (fun z => test_pos (S z).p) (fun z => (S z).query)) := by sorry

theorem forward (h : Effective S) :
    Fast (Select.addr (fun z => (S z).positive)
      (fun z => route (S z).p (S z).forward)) := by sorry

theorem reverse_val (s : Shape) (i : Fin s.memory) :
    (s.reverse i).val =
      if s.reverseAt i.val < s.out then s.reverseAt i.val else s.blank := by sorry

theorem reverse (h : Effective S) :
    Fast (Select.addr (fun z => bank_pos (S z).raw (S z).p) (fun z => (S z).reverse)) := by sorry

theorem ctl_val (s : Shape) (i : Fin s.out) :
    (enable s.raw s.p s.always i).val =
      if i.val < s.a+(s.p+1) then s.raw+1 else inputs s.raw+(s.p+1) := by sorry

theorem control (h : Effective S) :
    Fast (Select.addr (fun z => (S z).positive)
      (fun z => enable (S z).raw (S z).p (S z).always)) := by sorry

theorem printer (h : Effective S) :
    Generation.Uniform parameters _ (fun z => (S z).circuit) := by sorry

end Effective
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    flatten x (finProdFinEquiv (i,j)) = (x i).getLsbD j.val := by sorry

def readPair (x : Block b w) (p : Board.Site b) :=
  if p.1 then x.2 p.2.1 p.2.2 else x.1 p.2.1 p.2.2

def matrix (x : Block b w) : Bits (result b w) :=
  flatten (fun i => readPair x ((componentOrder b).symm i))

theorem matrix_at (x : Block b w) (p : Board.Site b) (j : Fin w) :
    matrix x (finProdFinEquiv (component b p.1 p.2.1 p.2.2,j)) = (readPair x p).getLsbD j.val := by sorry

def controls (x : Input r k τ) : Bits (2*(2*(r*r))*k) :=
  flatten (fun i => let p := (signalOrder r).symm i; Board.coord x p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem controls_at (x : Input r k τ) (arr im : Bool) (i j : Fin r) (t : Fin k) :
    controls x (finProdFinEquiv (signal r arr im i j,t)) =
      (Board.coord x arr im i j).getLsbD t.val := by sorry

def inlet (x : Input r k τ) : Bits (source r k τ) :=
  join (join (switches x) (code x.1.2.2.2.2.2)) (controls x)

def outgoing (x : Input r k τ) (z : ℤ) (b w : ℕ) : Bits (result b w) :=
  flatten (fun i => Board.word ((componentOrder b).symm i) x z w)

theorem outgoing_at (x : Input r k τ) (z : ℤ) (p : Board.Site b) (j : Fin w) :
    outgoing x z b w (finProdFinEquiv (component b p.1 p.2.1 p.2.2,j)) =
      (Board.word p x z w).getLsbD j.val := by sorry

theorem outgoing_matrix (x : Input r k τ) (z : ℤ) (b f : ℕ) :
    outgoing x z b (f+τ+3) = matrix (Arithmetic.output b f z x) := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    join x y ∘ combine e f = join (x ∘ e) (y ∘ f) := by sorry

theorem pair_order {A B : Type} [BitCircuit.Encoding A] [BitCircuit.Encoding B]
    (e : Fin m ≃ Fin (width A)) (f : Fin n ≃ Fin (width B)) (x : A) (y : B) :
    code (x,y) ∘ combine e f = join (code x ∘ e) (code y ∘ f) := by sorry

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
    (shape K d u r b κ τ).raw = width (Raw d u r b κ τ) := by sorry

theorem output_size (K d u r b κ τ : ℕ) :
    (shape K d u r b κ τ).out = width (Out K r b κ τ) := by sorry

theorem price (K d u r b κ τ : ℕ) :
    (shape K d u r b κ τ).circuit.length ≤ PulseSlot.price K d u r b κ τ := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fits : S.port ≤ S.total := by sorry

theorem front : S.start+S.pad ≤ S.total := by sorry

def state (x : Input S.r S.k S.τ) (y : Bits S.dst) (v : Bits S.pad) : Bits S.total :=
  fun i => if h : i.val < S.port then join (inlet x) (join y v) ⟨i,h⟩ else false

variable (x : Input S.r S.k S.τ) (y : Bits S.dst) (v : Bits S.pad)

theorem readIn (j : Fin S.start) (i : Fin S.total) (hi : i.val = j.val) :
    S.state x y v i = inlet x j := by sorry

theorem readOut (j : Fin S.dst) (i : Fin S.total) (hi : i.val = S.start+j.val) :
    S.state x y v i = y j := by sorry

theorem readTail (j : Fin S.pad) (i : Fin S.total) (hi : i.val = S.start+(S.dst+j.val)) :
    S.state x y v i = v j := by sorry

theorem ready : S.loader.Inputs (S.state x y v) x := by sorry

theorem values (f : Board.Site S.b → BitVec S.w)
    (hf : ∀ p : Board.Site S.b, ∀ j : Fin S.w,
      y (finProdFinEquiv (component S.b p.1 p.2.1 p.2.2,j)) = (f p).getLsbD j.val) :
    S.board.Values (S.state x y v) f := by sorry

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Represent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    values x b hu hp = values x b hr (by omega) := by sorry

theorem values_zero (hu : 2*r ≤ u) (hp : 0 < u) (hk : b^2 < x.n) :
    ∀ i, values x b hu hp i = 0 := by sorry

theorem source_order (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    code (x.src b hu hp) ∘ rawOrder K d u b e =
      (shape K d u r b κ τ).source (code x.control ∘ e) x.n (values x b hu hp) := by sorry

theorem load_order (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    code (x.load hr hb) ∘ loadOrder (K:=K) (d:=d) (u:=u) b e =
      if decide (x.n ≤ b^2) then
        (shape K d u r b κ τ).packet (code x.control ∘ e) x.n (values x b hu hp)
      else zeros (shape K d u r b κ τ).load := by sorry

theorem out_order (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    code (x.dst hr hb) ∘ outOrder K d u b e =
      (shape K d u r b κ τ).result (code x.control ∘ e) x.n (values x b hu hp)
        (decide (x.n ≤ b^2)) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem outside (y' : Bits S.dst) : S.board.Outside (S.state x y v) (S.state x y' v) := by sorry

theorem run_basis {P : Circuit S.d} {z : BitVec S.d}
    (hp : run P (ket (zeros S.d)) = ket (code z)) :
    run (S.gates P) (ket (S.state x (zeros S.dst) v)) =
      ket (S.state x (outgoing x z.toInt S.b S.w) v) := by sorry

theorem pair_ket (u : Bits n) (v : Bits m) :
    tagged u (ket v) = ket (join u v) := by sorry

theorem triple_ket (a : Bits n) (b : Bits m) (v : Bits d) :
    tagged a (tagged b (ket v)) = ket (join a (join b v)) := by sorry

theorem ket_state :
    ReachPad S.fits (tagged (inlet x) (tagged y (ket v))) = ket (S.state x y v) := by sorry

theorem run_all {P : Circuit S.d} {z : BitVec S.d}
    (hp : run P (ket (zeros S.d)) = ket (code z)) (u : Space S.pad) :
    run (S.gates P) (ReachPad S.fits (tagged (inlet x) (tagged (zeros S.dst) u))) =
      ReachPad S.fits (tagged (inlet x) (tagged (outgoing x z.toInt S.b S.w) u)) := by sorry

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (outState K d u b e (ket (code (x.dst hr hb)))) := by sorry

theorem expansion (x : Slice K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    ∑ z, branch b x.values x.label z • ket (code ((x.row z).dst hr hb)) =
        tagged (code x.control) (x.target hr hb) := by sorry

theorem prepare (x : Slice K d r κ τ) (e : Order r κ τ)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    let S := shape K d u r b κ τ
    run S.circuit (ReachPad S.fits (rawState K d u b e (x.source b hu hp))) =
      ReachPad (Nat.le_add_left S.out S.memory)
        (outState K d u b e (tagged (code x.control) (x.target hr hb))) := by sorry

theorem linear {I : Type} [Fintype I] (x : I → Slice K d r κ τ) (μ : I → ℂ)
    (e : Order r κ τ) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    let S := shape K d u r b κ τ
    let v := ReachPad S.fits (rawState K d u b e (∑ i, μ i • (x i).source b hu hp))
    let y := ReachPad (Nat.le_add_left S.out S.memory)
      (outState K d u b e (∑ i, μ i • tagged (code (x i).control) ((x i).target hr hb)))
    run S.circuit v = y ∧ run (dagger S.circuit) y = v := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem dst_pos : 0 < S.dst := by sorry

def gap : Field S.total (S.dst+S.pad) := ⟨S.start,S.fits⟩

def room := S.gap.atField (dagger (SmallUniform.shift S.dst S.pad))
def program (P : Circuit S.d) := S.room ++ S.gates P

theorem room_length : S.room.length = S.pad := by sorry

theorem program_length (P : Circuit S.d) :
    (S.program P).length ≤ S.pad + Loader.charge S.r S.w P.length := by sorry

theorem move (a : Bits S.start) (u : Space S.pad) :
    run S.room (ReachPad S.front (tagged a u)) =
      ReachPad S.fits (tagged a (tagged (zeros S.dst) u)) := by sorry

theorem compute {P : Circuit S.d} {z : BitVec S.d}
    (hp : run P (ket (zeros S.d)) = ket (code z))
    (x : Input S.r S.k S.τ) (u : Space S.pad) :
    run (S.program P) (ReachPad S.front (tagged (inlet x) u)) =
      ReachPad S.fits (tagged (inlet x) (tagged (outgoing x z.toInt S.b S.w) u)) := by sorry

variable {Q : ℕ → Shape}

theorem room_uniform (h : Sizes Q) :
    Uniform parameters (fun q => (Q q).total) (fun q => (Q q).room) := by sorry

theorem program_uniform (h : Sizes Q) {P : ∀ q, Circuit (Q q).d}
    (hp : Uniform parameters (fun q => (Q q).d) P) :
    Uniform parameters (fun q => (Q q).total) (fun q => (Q q).program (P q)) := by sorry

end Shape

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => width (Input (R z) (P z) (T z))) := by sorry

theorem effective (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Effective (fun z => shape (L z) (D z) (U z) (R z) (B z) (P z) (T z)) := by sorry

theorem printer (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Generation.Uniform parameters _
      (fun z => (shape (L z) (D z) (U z) (R z) (B z) (P z) (T z)).circuit) := by sorry

theorem setup_width (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Fast (fun z => Empty.size (D z) (U z) (R z) (B z) (P z) (T z)) := by sorry

theorem setup_printer (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Generation.Uniform parameters _
      (fun z => Empty.gates (D z) (U z) (R z) (B z) (P z) (T z)) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    widthAxis i = 2*d ∧ i.unpair.1 = key r q d := by sorry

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
    Fast (fun i => TensorCall.InputWidth (m i ^ 2) (m i)) := by sorry

theorem sizes : Sizes shape := by sorry

def loader (Z : Arithmetic.Request → ℤ) (i : ℕ) : Circuit (shape i).total :=
  (shape i).program (prepare Z i.unpair.1)

theorem uniform (hz : Fast Z) :
    Uniform parameters (fun i => (shape i).total) (loader Z) := by sorry

theorem inverse (hz : Fast Z) :
    Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) := by sorry

end Requests

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad ho (ket (join (one (decide (y.val = 0))) v)) := by sorry

theorem flag_order {t : ℕ} (x : Bits (front r κ τ)) (y : Fin d) (z : Bits t)
    (ht : t = back b u)
    (hi : front r κ τ + (Nat.clog 2 d+t) ≤ Empty.size d u r b κ τ)
    (ho : 1+(front r κ τ + (Nat.clog 2 d+t)) ≤ Empty.size d u r b κ τ) :
    let v := join x (join (code y) z)
    run (Empty.gates d u r b κ τ) (ReachPad hi (ket v)) =
      ReachPad ho (ket (join (one (decide (y.val = 0))) v)) := by sorry

abbrev Axes (r κ : ℕ) := Equiv.Perm (Fin (Fan.bytes r κ))

def controlOrder (τ : ℕ) (e : Axes r κ) : Order r κ τ := combine (Equiv.refl _) e

abbrev pre (d u r b κ τ : ℕ) := front r κ τ + (Nat.clog 2 d + b^2 * Nat.clog 2 u)

def portOrder (d u b τ : ℕ) (e : Axes r κ) :
    Fin (pre d u r b κ τ) ≃ Fin (width (Port d u r b κ τ)) :=
  combine (combine (Equiv.refl _) e) (combine (Equiv.refl _) (Field.order (b^2) u))

def portState (d u b τ : ℕ) (e : Axes r κ) :=
  PulseRoutePlace.transport (portOrder d u b τ e).symm

theorem pre_size (d u r b κ τ : ℕ) : pre d u r b κ τ = width (Port d u r b κ τ) := by sorry

theorem pre_fits (d u r b κ τ : ℕ) : pre d u r b κ τ ≤ Empty.size d u r b κ τ := by sorry

theorem raw_fits (K d u r b κ τ : ℕ) : (shape K d u r b κ τ).raw ≤ Empty.size d u r b κ τ := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      192*(40*Arithmetic.unit k w+40*Arithmetic.unit k w) := by sorry

theorem charge (hr : 0 < r) (hb : 2*r ≤ b) {u τ : ℕ} (hd : d ≤ u+τ+3) (k : ℕ) :
    Loader.charge r (u+τ+3) d ≤ 192*Arithmetic.budget b k τ u := by sorry

theorem program_cost (hr : 0 < r) (hb : 2*r ≤ b) {u τ : ℕ} (hd : d ≤ u+τ+3) (k : ℕ) :
    TensorCall.InputWidth (b^2) b + Loader.charge r (u+τ+3) d ≤
      Arithmetic.stageLoad r b k τ u := by sorry

theorem scaled (i : ℕ) :
    (shape i).d = Arithmetic.work (precision i) + 3 := by sorry

theorem cost (Z : Arithmetic.Request → ℤ) (i : ℕ) :
    (loader Z i).length ≤
      Arithmetic.stageLoad (rank i) (dim i) (widthAxis i) (ticks (precision i))
        (Arithmetic.work (precision i)) := by sorry

end Requests

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    1+pre d u r b κ τ ≤ Empty.size d u r b κ τ := by sorry

theorem ordered_flag (K : ℕ) (e : Axes r κ) (x : Port d u r b κ τ) :
    run (Empty.gates d u r b κ τ)
      (ReachPad (pre_fits d u r b κ τ) (portState d u b τ e (ket (code x)))) =
    ReachPad (raw_fits K d u r b κ τ)
      (rawState K d u b (controlOrder τ e) (ket (code (supply x)))) := by sorry

theorem setup (x : Slice K d r κ τ) (hx : x.actual) (e : Axes r κ) (b : ℕ)
    (hu : 2*r ≤ u) (hp : 0 < u) :
    run (Empty.gates d u r b κ τ)
      (ReachPad (pre_fits d u r b κ τ) (portState d u b τ e (x.start b hu hp))) =
    ReachPad (raw_fits K d u r b κ τ)
      (rawState K d u b (controlOrder τ e) (x.source b hu hp)) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    outgoing x (bankWord Z i.unpair.1).toInt (shape i).b (shape i).w = encoded Z i x := by sorry

def dst (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) (u : Space (payload i)) :=
  ReachPad (shape i).fits (tagged (inlet x) (tagged (encoded Z i x) u))

theorem recode (S : Shape) (P : Circuit S.d) (z : BitVec S.d)
    (hp : run P (ket (NandCompiler.zeros S.d)) = ket (BitCircuit.code z))
    (x : Arithmetic.Input S.r S.k S.τ) (u : Space S.pad) (y : Bits S.dst)
    (he : outgoing x z.toInt S.b S.w = y) :
    run (S.program P) (ReachPad S.front (tagged (inlet x) u)) =
      ReachPad S.fits (tagged (inlet x) (tagged y u)) := by sorry

abbrev program (Z : Arithmetic.Request → ℤ) (i : ℕ) : Circuit (shape i).d :=
  prepare Z i.unpair.1

abbrev coefficient (Z : Arithmetic.Request → ℤ) (i : ℕ) : BitVec (shape i).d :=
  bankWord Z i.unpair.1

theorem coefficient_run (Z : Arithmetic.Request → ℤ) (i : ℕ) :
    run (program Z i) (ket (NandCompiler.zeros (shape i).d)) =
      ket (BitCircuit.code (coefficient Z i)) := by sorry

theorem loads (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) (u : Space (payload i)) :
    run (loader Z i) (src i x u) = dst Z i x u := by sorry

theorem unloads (Z : Arithmetic.Request → ℤ) (i : ℕ) (x : domain i) (u : Space (payload i)) :
    run (dagger (loader Z i)) (dst Z i x u) = src i x u := by sorry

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
          (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹ := by sorry

end Requests

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Loader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fits₁ (K d u r b κ τ : ℕ) : Empty.size d u r b κ τ ≤ size K d u r b κ τ := by sorry

theorem fits₂ (K d u r b κ τ : ℕ) : (shape K d u r b κ τ).wires ≤ size K d u r b κ τ := by sorry

theorem input (K d u r b κ τ : ℕ) : pre d u r b κ τ ≤ size K d u r b κ τ := by sorry

theorem output (K d u r b κ τ : ℕ) : (shape K d u r b κ τ).out ≤ size K d u r b κ τ := by sorry

def circuit (K d u r b κ τ : ℕ) : Circuit (size K d u r b κ τ) :=
  widen (fits₁ K d u r b κ τ) (Empty.gates d u r b κ τ) ++
  widen (fits₂ K d u r b κ τ) (shape K d u r b κ τ).circuit

theorem length (K d u r b κ τ : ℕ) :
    (circuit K d u r b κ τ).length ≤
      PulseSlot.overhead d u r b κ τ + PulseSlot.price K d u r b κ τ := by sorry

theorem cost (K d u r b κ τ : ℕ) :
    (circuit K d u r b κ τ).length + (dagger (circuit K d u r b κ τ)).length ≤
      PulseSlot.fullPrice K d u r b κ τ := by sorry

theorem widened {a b c m : ℕ} (C : Circuit c) (h : c ≤ m)
    {x : Space a} {y : Space b} {hi : a ≤ c} {ho : b ≤ c}
    (he : run C (ReachPad hi x) = ReachPad ho y) :
    run (widen h C) (ReachPad (hi.trans h) x) = ReachPad (ho.trans h) y := by sorry

theorem action (x : Slice K d r κ τ) (hx : x.actual) (e : Axes r κ)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    run (circuit K d u r b κ τ)
      (ReachPad (input K d u r b κ τ) (portState d u b τ e (x.start b hu hp))) =
      ReachPad (output K d u r b κ τ)
        (outState K d u b (controlOrder τ e) (tagged (code x.control) (x.target hr hb))) := by sorry

end Loader
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    join x y (halves n (a,j)) = if a then y j else x j := by sorry

abbrev Words (b w : ℕ) := Fin b → Fin b → BitVec w

def one (b w : ℕ) : (Fin b × Fin b) × Fin w ≃ Fin (width (Words b w)) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (loc (Fin b) w)).trans
    (loc (Fin b) (width (Fin b → BitVec w))))

theorem one_read (X : Words b w) (i j : Fin b) (u : Fin w) :
    code X (one b w ((i,j),u)) = (X i j).getLsbD u.val := by sorry

def pair (b w : ℕ) : Board.Site b × Fin w ≃ Fin (width (Block b w)) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (one b w)).trans
    (halves (width (Words b w))))

theorem pair_read (X : Block b w) (p : Board.Site b) (u : Fin w) :
    code X (pair b w (p,u)) = (readPair X p).getLsbD u.val := by sorry

def four (r k : ℕ) : (Bool × Board.Site r) × Fin k ≃ Fin (Fan.bytes r k) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (pair r k)).trans
    (halves (width (Block r k))))

theorem four_read (x : Input r k τ) (a im : Bool) (i j : Fin r) (u : Fin k) :
    code x.2 (four r k ((a,im,i,j),u)) = (Board.coord x a im i j).getLsbD u.val := by sorry

def matrixOrder (b w : ℕ) : Fin (result b w) ≃ Fin (width (Block b w)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (componentOrder b).symm (Equiv.refl _)).trans
    (pair b w))

def signalMap (r k : ℕ) : Fin (2*(2*(r*r))*k) ≃ Fin (Fan.bytes r k) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (signalOrder r).symm (Equiv.refl _)).trans
    (four r k))

theorem matrix_read (X : Block b w) : code X ∘ matrixOrder b w = matrix X := by sorry

theorem signal_read (x : Input r k τ) : code x.2 ∘ signalMap r k = controls x := by sorry

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Loader TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => size (L z) (D z) (U z) (R z) (B z) (P z) (T z)) := by sorry

theorem uniform (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) :
    Generation.Uniform parameters _
      (fun z => circuit (L z) (D z) (U z) (R z) (B z) (P z) (T z)) := by sorry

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

theorem r_fast : Fast r := by sorry

theorem b_fast : Fast b := by sorry

theorem κ_fast : Fast κ := by sorry

theorem τ_fast : Fast τ := by sorry

theorem u_fast : Fast (fun x => Nat.clog 2 (u x)) := by sorry

theorem wires_fast : Fast wires := by sorry

theorem generated : Generation.Uniform parameters wires gates := by sorry

theorem generated_inverse : Generation.Uniform parameters wires (fun z => dagger (gates z)) := by sorry

end Request
end Loader
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Inlet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads (code (b,x)) 0 b := by sorry

theorem Reads.snd {A : Type} [BitCircuit.Encoding A] {a : Bool} {x : A} {i : ℕ}
    (h : Reads (code x) i a) (b : Bool) : Reads (code (b,x)) (1+i) a := by sorry

theorem paramWidth (τ : ℕ) : dataStart τ = width (Params τ) := by sorry

theorem controlsWidth (r k : ℕ) : 2*(2*(r*r))*k = Fan.bytes r k := by sorry

theorem size (r k τ : ℕ) : source r k τ = width (Input r k τ) := by sorry

theorem header_read (x : Input r k τ) :
    code x.1 ∘ finCongr (paramWidth τ) = join (switches x) (code x.1.2.2.2.2.2) := by sorry

def all (r k τ : ℕ) : Fin (source r k τ) ≃ Fin (width (Input r k τ)) :=
  RowMove.combine (finCongr (paramWidth τ)) (signalMap r k)

theorem input_read (x : Input r k τ) : code x ∘ all r k τ = inlet x := by sorry

def axes (r k : ℕ) : RowMove.Axes r k :=
  (finCongr (controlsWidth r k).symm).trans (signalMap r k)

theorem order_eq (r k τ : ℕ) :
    (finCongr (size r k τ)).trans (RowMove.controlOrder τ (axes r k)) = all r k τ := by sorry

theorem same_control (x : Input r k τ) :
    code x ∘ RowMove.controlOrder τ (axes r k) ∘ finCongr (size r k τ) = inlet x := by sorry

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Loader Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem performs (K d u r b κ τ : ℕ) : Performs K d u r b κ τ (circuit K d u r b κ τ) := by sorry

namespace Request
open SignalCopy.Port (pack k m r b κ τ)
open FourierSchur.OriginalAlphabet.Empty.Request (d u)
open PulseRoute (widthN)

theorem fields (K k₀ m₀ r₀ b₀ κ₀ τ₀ : ℕ) :
    let z := key K k₀ m₀ r₀ b₀ κ₀ τ₀
    let x := z.unpair.2
    (z.unpair.1,d x,u x,r x,b x,κ x,τ x) =
      (K,2^widthN (k₀+m₀),2^(Nat.clog 2 r₀+1),r₀,b₀,κ₀,τ₀) := by sorry

theorem complete :
    Generation.Uniform parameters wires gates ∧
    Generation.Uniform parameters wires (fun z => dagger (gates z)) ∧
    ∀ z : ℕ, let x := z.unpair.2
    Performs z.unpair.1 (d x) (u x) (r x) (b x) (κ x) (τ x) (gates z) := by sorry

end Request
end Loader
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Conjugate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (circuit A V).length = A.length + V.length + A.length := by sorry

theorem exact (A : Circuit M) (V : Circuit N)
    (hi : m ≤ M) (ho : n ≤ M) (h : n ≤ N) (x y : Space m) (v w : Space n)
    (hx : run A (ReachPad hi x) = ReachPad ho v)
    (hy : run A (ReachPad hi y) = ReachPad ho w) :
    ‖defect (circuit A V) (hi.trans (le_max_left M N)) x y‖ =
      ‖defect V h v w‖ := by sorry

theorem uniform {m n : ℕ → ℕ} {A : ∀ z, Circuit (m z)} {V : ∀ z, Circuit (n z)}
    (hm : Fast m) (hn : Fast n) (ha : Generation.Uniform parameters _ A)
    (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _ (fun z => circuit (A z) (V z)) := by sorry

end Around
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem tagged_ket (x : Bits m) (y : Bits n) : tagged x (ket y) = ket (join x y) := by sorry

theorem tagged_order (e : Fin m ≃ Fin n) (f : Fin a ≃ Fin b) (x : Bits n) (y : Space b) :
    PulseRoutePlace.transport (combine e f).symm (tagged x y) =
      tagged (x ∘ e) (PulseRoutePlace.transport f.symm y) := by sorry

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
      tagged (code R ∘ e) (packetState K b e y) := by sorry

theorem packet_defect (U : Circuit N) (h : n ≤ N) (z : Bits m) (x y : Space n) :
    ‖defect (beside m U) (Nat.add_le_add_left h m) (tagged z x) (tagged z y)‖ =
      ‖defect U h x y‖ := by sorry

theorem beside_uniform {W L : ℕ → ℕ} {U : ∀ z, Circuit (L z)}
    (hw : Fast W) (hl : Fast L) (h : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters _ (fun z => beside (W z) (U z)) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Transport
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    letters b = Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b := by sorry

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
    payloadState r k τ b (tagged (code x) v) = tagged (inlet x) (letterState b v) := by sorry

theorem tensor_apply (x : Block b w) (v : Space (letters b)) :
    tensorState b w (tagged (code x) v) = tagged (matrix x) (letterState b v) := by sorry

def bodyOrder (r k τ b : ℕ) :
    Fin (inSize r k τ b) ≃ Fin (RowMove.shape 0 1 1 r b k τ).load :=
  combine (finCongr (size r k τ)) (finCongr (letters_width b))

theorem combine_trans {j l : ℕ}
    (f : Fin n ≃ Fin m) (g : Fin a ≃ Fin b) (u : Fin m ≃ Fin j) (v : Fin b ≃ Fin l) :
    (combine f g).trans (combine u v) = combine (f.trans u) (g.trans v) := by sorry

theorem row_agrees (r k τ b : ℕ) :
    (bodyOrder r k τ b).trans
      (RowMove.loadOrder (K:=0) (d:=1) (u:=1) b (RowMove.controlOrder τ (axes r k))) =
    payloadOrder r k τ b := by sorry

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end
