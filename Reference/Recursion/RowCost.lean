import Reference.Recursion.Plain
import Reference.Recursion.Signature
import Reference.Recursion.OrderBook

-- Recursive Compiler Row Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluate the actual boundary at its own capacity and charge the
global register and each basis change at capacity M. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7900
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open RowRecursionPrint.Stage (allowance)
open RowRecursionPrice (tolerance)
open Direct.Explicit.Restricted (ordinary)
open MainPhysical (multiplier)

theorem row_cost (K e : ℕ) (A B : ℝ) (ha : 0<A) :
    ∃ C c : ℕ, 0<C ∧ 3≤c ∧ ∀ {M d v L : ℕ}, 1≤L → 1≤M → (M:ℝ)≤Real.exp (B*L) →
      2≤d → 1≤v → d*v≤M →
      Within M L (M*(multiplier K A B * L)^e) (ordinary (d*v) d v (tolerance A L)) C c := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Full Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run either the actual direct supplier or a substituted width-limited
call through the same ordinary circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical RowExtension
open RowRecursionPrice (tolerance)
open Direct.Explicit (device Parts circuit)
open Direct.Explicit.Restricted (Action Valid ordinary)
open SmallUniform (baseFit coherent_direct)
variable {d v L : ℕ} {A : ℝ}

theorem restricted_call {F : Direct.Explicit.Box} {n : ℕ} {g δ : ℝ}
    (hw : RectRegisters.W n ≤ F.1) (hf : SmallUniform.PacketBoth hw F.2 g δ) (v : ℕ) :
    Direct.Explicit.Restricted.Action (F:=F) v hw δ := by sorry

theorem ports (hd : 2≤d) (hv : 1≤v) (ha : 0<A) (hl : 7≤(L:ℝ)) :
    let hn : 1≤d*v := Nat.mul_pos (by omega) hv
    let ε := tolerance A L
    let U := Direct.Explicit.device (d*v) (ε/8)
    (∃ p : Parts, Valid hn hd hv ε p) ∧
    Direct.Explicit.Restricted.Action (F:=U) v (baseFit (d*v) (ε/8)) (ε/8) := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Placement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The mandatory-stop and promised-input versions consume the same
four layer calls and the same two supplied gate lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open TransformReduction (Machine)
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input)
variable {L M u s w N b q C c J K j k : ℕ} {T : Machine} {lib : Library} {A H : ℝ} {E F : Cell}

def both (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ) (E F : Cell)
    (lib : Library) (b q C c J K j k : ℕ) (H : ℝ) : Prop :=
  Strict.certified x T N A E F ∧
  result x T N A E F lib b J K (q + 3*j) (3*k) H ∧
  ∀ P Q : Machine, P (pack N L M u s w) = E → Q (pack N L M u s w) = F →
    let p := Insertion.program T P Q (pack N L M u s w)
    Paid lib p.2 (C*M*L^c+J+3*j) (4*b+3*k+K) H ∧
    Paid lib (dagger p.2) (C*M*L^c+J+3*j) (4*b+3*k+K) H

theorem placed (x : Input L M u s w) (h : Within M L b q C c)
    (p : four T lib b H (pack N L M u s w))
    (a : Paid lib E.2 J K H) (d : Paid lib F.2 (q+3*j) (3*k) H)
    (r : Strict.certified x T N A E F) : both x T N A E F lib b q C c J K j k H := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Local Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The combined circuit, on the same device library, admits independent
substitutions at the recursive and Fourier ports. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open TransformReduction (Machine)
open RowRecursionPrice (Input tolerance width delta)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit (circuit Parts Box)
open Direct.Explicit.Restricted (ordinary Valid)
open Direct (Enc)
variable {M u s w N L b J K j k C c : ℕ} {A B H : ℝ} {T : Machine} {lib : Library}

def Run (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ)
    (lib : Library) (b C c : ℕ) (H : ℝ) (p : Parts) (E U : Box) (J K j k : ℕ) : Prop :=
  let d := 2*delta L u
  let v := width M u w
  let hn : 1≤d*v := (RowRecursionPrice.boundary_ok x).1
  let F := circuit hn hn p U
  let q := ordinary (d*v) d v (tolerance A L)
  F.2.length ≤ q+3*U.2.length ∧
  both x T N A E F lib b q C c J K j k H

def usable (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ)
    (lib : Library) (b C c : ℕ) (H : ℝ) (p : Parts) : Prop :=
  let d := 2*delta L u
  let v := width M u w
  let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
  let ε := tolerance A L
  ∀ (E U : Box) (J K j k : ℕ),
    Enc E (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) ε →
    (∃ hw : RectRegisters.W (d*v) ≤ U.1, Direct.Explicit.Restricted.Action (F:=U) v hw (ε/8)) →
    Paid lib E.2 J K H → Paid lib U.2 j k H → Run x T N A lib b C c H p E U J K j k

theorem combine (x : Input L M u s w) (hM : (M:ℝ)≤Real.exp (B*L))
    (h₇ : 7≤(L:ℝ)) (hL : 840+5*B+(A+1)≤(L:ℝ))
    (hf : Calls.Family x T N (tolerance A L)) (ht : four T lib b H (pack N L M u s w)) :
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let hn := (RowRecursionPrice.boundary_ok x).1
    let hv := (RowRecursionPrice.width_ok x).1
    let ε := tolerance A L
    Within M L b (ordinary (d*v) d v ε) C c →
    ∀ p : Parts, Valid hn hd hv ε p → usable x T N A lib b C c H p := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Scope Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A circuit choice with explicit recursive and Fourier witnesses in
addition to the universal substitution law. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open InteractionLayerNext (Printed Installed)
open RowExtension (Book Paid)
open InteractionLayerNext.Rows (pack)
open MainPhysical (multiplier interpret four_calls)
open RowRecursionPrice (Input width retained delta tolerance)
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (Receipt)
variable {V T : Machine} {t K e : ℕ}

open Direct.Explicit (Parts)
open Direct.Explicit.Restricted (ordinary Valid)
variable {L M u s w N b C c : ℕ} {A B H : ℝ} {lib : Library}

def Local (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ)
    (lib : Library) (b C c : ℕ) (H : ℝ) : Prop :=
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega
    let hc : 2≤d+(s-u) := by omega
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hv := (RowRecursionPrice.width_ok x).1
    let hb := (RowRecursionPrice.boundary_ok x).1
    let hj : 1≤RowRecursionChild.cap M (d+(s-u)) v := le_min hm (Nat.mul_pos (by omega) hv)
    let ε := tolerance A L
    let U := Direct.Explicit.device (d*v) (ε/8)
    L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧ (d+(s-u))*v≤6*M ∧
    Within M L b (ordinary (d*v) d v ε) C c ∧
    ∃ p : Parts, Valid hb hd hv ε p ∧ usable x T N A lib b C c H p ∧
      ∃ E : Cell, Receipt hj hc hv ε E ∧
        Run x T N A lib b C c H p E U E.2.length 0 U.2.length 0

theorem local_run (x : Input L M u s w) (ha : 0<A) (hM : (M:ℝ)≤Real.exp (B*L))
    (h₇ : 7≤(L:ℝ)) (hL : 840+5*B+(A+1)≤(L:ℝ))
    (hf : Calls.Family x T N (tolerance A L)) (ht : four T lib b H (pack N L M u s w))
    (h : Within M L b (ordinary (2*delta L u*width M u w) (2*delta L u) (width M u w)
      (tolerance A L)) C c) : Local x T N A lib b C c H := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Instantiated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Install the layer once, then quantify over both precision constants,
all admissible dimensions, and both circuit substitutions. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open InteractionLayerNext (Printed Installed)
open RowExtension (Book Paid)
open InteractionLayerNext.Rows (pack)
open MainPhysical (multiplier interpret four_calls)
open RowRecursionPrice (Input width retained delta tolerance)
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (Receipt)
variable {V T : Machine} {t K e : ℕ}

def deployed (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ (A B : ℝ), 0<A → ∃ C c : ℕ, 0<C ∧ 3≤c ∧ ∀ {L M u s w : ℕ}, ∀ x : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7≤(L:ℝ) → 840+5*B+(A+1)≤(L:ℝ) →
    let N := multiplier K A B * L
    let z := pack N L M u s w
    let ε := tolerance A L
    let b := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V (interpret T) lib N L M u s w b rate H ε bills) ∧
      Calls.price T 0 z+Calls.price T 1 z+Calls.price T 2 z+Calls.price T 3 z ≤
        4*b*(1+rate)+24*b ∧
      four T lib b H z ∧ Local x T N A lib b C c H

theorem provide (ht : Printed T) (ho : MainPhysical.Ordered V T t K e)
    (p : four_calls V T t K e) : deployed V T t K e := by sorry

theorem implementation :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧ four_calls V T t K e ∧
      Insertion.family V T t K e ∧ Strict.actual V T t K e ∧ deployed V T t K e ∧
      ∀ A B : ℝ, 0 < A → MainPhysical.rows_run V (interpret T) t K e A B := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end
