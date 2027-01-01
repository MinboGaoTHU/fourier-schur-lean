import FourierSchur.Recursion.RowBounds

-- Recursive Compiler Silent
section

/-! Use the printed Fourier list from the row address, including the
same integer precision used in the error bound. -/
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

def Wired (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ)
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
    let U := Direct.Explicit.Binary.actual (pack N L M u s w)
    L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧ (d+(s-u))*v≤6*M ∧
    Within M L b (ordinary (d*v) d v ε) C c ∧
    ∃ p : Parts, Valid hb hd hv ε p ∧ usable x T N A lib b C c H p ∧
      ∃ E : Cell, Receipt hj hc hv ε E ∧
        Run x T N A lib b C c H p E U E.2.length 0 U.2.length 0

theorem select (x : Input L M u s w) (ha : (A+1)*L≤N)
    (h : Local x T N A lib b C c H) :
    Wired x T N A lib b C c H := by
  unfold Local at h
  unfold Wired
  intro d v hd hc hm hv hb hj ε U
  obtain ⟨f,h₁,h₂,h₃,g,p,hp,u,E,hE,_⟩ := h
  have q : ∃ hw : RectRegisters.W (d*v) ≤ U.1,
      Direct.Explicit.Restricted.Action (F:=U) v hw (ε/8) := by
    unfold U
    rw [Direct.Explicit.Binary.decode]
    exact Direct.Explicit.Binary.action ha _ _
  exact ⟨f,h₁,h₂,h₃,g,p,hp,u,E,hE,u E U _ _ _ _ hE.encoder q
    (Paid.gates lib E.2 H) (Paid.gates lib U.2 H)⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Closed Loop
section

/-! The same printed Fourier machine is called at the packed address
of the four basis changes, before any dimension is chosen. -/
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

def using_wire (V T : Machine) (t K e : ℕ) : Prop :=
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
      four T lib b H z ∧ Wired x T N A lib b C c H

theorem attach (h : deployed V T t K e) : using_wire V T t K e := by
  intro A B ha
  obtain ⟨C,c,hC,hc,h⟩ := h A B ha
  refine ⟨C,c,hC,hc,?_⟩
  intro L M u s w x hb h₇ hL N z ε b H
  obtain ⟨lib,G,R,δ,hg,hr,hi,paid,pay,q,g⟩ := h x hb h₇ hL
  have ha' := (MainPhysical.clocks x hb K A).2.1
  exact ⟨lib,G,R,δ,hg,hr,hi,paid,pay,q,select x ha' g⟩

theorem integrated :
    Printed Direct.Explicit.Binary.actual ∧
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧ four_calls V T t K e ∧
      Insertion.family V T t K e ∧ Strict.actual V T t K e ∧ using_wire V T t K e ∧
      ∀ A B : ℝ, 0 < A → MainPhysical.rows_run V (interpret T) t K e A B := by
  obtain ⟨V,T,t,K,e,hv,ht,hp,hf,hu,hs,g,hr⟩ := implementation
  exact ⟨Direct.Explicit.Binary.printed,V,T,t,K,e,hv,ht,hp,hf,hu,hs,attach g,hr⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end
