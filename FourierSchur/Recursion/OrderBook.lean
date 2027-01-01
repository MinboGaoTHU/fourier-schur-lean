import FourierSchur.Recursion.TapePrice
import FourierSchur.Recursion.Termination

-- Recursive Compiler Order Book
section

/-! Install the four transformations and price both orientations of the controlled circuit. -/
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

def scheduled (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ (A B : ℝ), 0<A → ∀ {L M u s w : ℕ}, ∀ x : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7≤(L:ℝ) → 840+5*B+(A+1)≤(L:ℝ) →
    let N := multiplier K A B * L
    let z := pack N L M u s w
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega
    let hc : 2≤d+(s-u) := by omega
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hv := (RowRecursionPrice.width_ok x).1
    let hb := (RowRecursionPrice.boundary_ok x).1
    let hj : 1≤RowRecursionChild.cap M (d+(s-u)) v := le_min hm (Nat.mul_pos (by omega) hv)
    let ε := tolerance A L
    let b := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V (interpret T) lib N L M u s w b rate H ε bills) ∧
      Calls.price T 0 z+Calls.price T 1 z+Calls.price T 2 z+Calls.price T 3 z ≤
        4*b*(1+rate)+24*b ∧
      L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧ (d+(s-u))*v≤6*M ∧
      four T lib b H z ∧
      ∃ F : Cell, Receipt (show 1≤d*v from hb) hd hv ε F ∧
        (∀ E : Cell, Enc E (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) ε →
          ∀ J K' j k, Paid lib E.2 J K' H → Paid lib F.2 j k H →
            result x T N A E F lib b J K' j k H) ∧
        ∃ E : Cell, Receipt hj hc hv ε E ∧ result x T N A E F lib b E.2.length 0 F.2.length 0 H

theorem book (ht : Printed T) (ho : MainPhysical.Ordered V T t K e)
    (p : four_calls V T t K e) : scheduled V T t K e := by
  intro A B ha L M u s w x hb h₇ hL N z d v hd hc hm hv hn hj ε b H
  obtain ⟨lib,G,R,δ,hg,hr,hi,paid,acts,pay⟩ := p A B ha x hb
  obtain ⟨hk,hA,hM,hs⟩ := MainPhysical.clocks x hb K A
  have q := issue ht ho hk x ha hA hM hs hg hi
  obtain ⟨E,F,hE,hF,f,w₁,w₂,w₃⟩ := Insertion.both x ha h₇
  have hm' : (M:ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr x.area).trans hb
  have a := Strict.certify x hm' h₇ hL acts
  exact ⟨lib,G,R,δ,hg,hr,hi,paid,pay,f,w₁,w₂,w₃,q,F,hF,
    fun S hS _ _ _ _ h1 h2 => realize x q h1 h2 (a S F hS hF.encoder),
    E,hE,realize x q (Paid.gates lib E.2 H) (Paid.gates lib F.2 H) (a E F hE.encoder hF.encoder)⟩

theorem schedule :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧ four_calls V T t K e ∧
      Insertion.family V T t K e ∧ Strict.actual V T t K e ∧ scheduled V T t K e ∧
      ∀ A B : ℝ, 0 < A → MainPhysical.rows_run V (interpret T) t K e A B := by
  obtain ⟨V,T,t,K,e,hv,_,hi,hp,hf,hr⟩ := MainPhysical.Digital.row_supply
  exact ⟨V,T,t,K,e,hv,hp.1,hp,hf,Insertion.deploy hi hp.1 hp.2.1,Strict.build hf,
    book hp.1 hp.2.1 hf,hr⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end
