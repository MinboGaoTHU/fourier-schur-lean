import FourierSchur.Recursion.Direct
import FourierSchur.Hecke.BasisChange
import FourierSchur.Recursion.Price

-- Main Physical Row Supply
section

/-! The four basis changes are supplied by a concrete fixed device for
all row parameters. The raw and interpreted calls use the same printer. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open InteractionLayerNext
open CircuitPrinter (Family)

theorem row_supply :
    ∃ (V T : Family) (t K e : ℕ), Printed V ∧ 40 ≤ t ∧ hardware V t K ∧
      row_program V T t K e ∧ four_calls V T t K e ∧
      ∀ A B : ℝ, 0 < A → rows_run V (interpret T) t K e A B := by
  obtain ⟨V,T,t,K,e,hv,ht,hi,hp,_⟩ := shared_device
  have ho : Ordered V T t K e := hp.2.1
  exact ⟨V,T,t,K,e,hv,ht,hi,hp,compile_four hi hp.1 ho,
    fun A B ha => rows_deploy hi (by omega) ho.rows A B ha⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Deployment
section

/-! Concrete implementation of both sides of the insertion in Algorithm 5.2.
The installation and the binary printer are chosen before either the
accuracy exponent or the family of tableau amplitudes is specified. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open InteractionLayerNext
open CircuitPrinter (Family)

theorem printed_endpoints :
    ∃ (V T : Family) (t K e : ℕ), Printed V ∧ 40 ≤ t ∧ hardware V t K ∧
      row_program V T t K e ∧ four_calls V T t K e ∧
      endpoints V T t K e ∧
      ∀ A B : ℝ, 0 < A → rows_run V (interpret T) t K e A B := by
  obtain ⟨V,T,t,K,e,hv,ht,hw,hp,hf,hr⟩ := row_supply
  exact ⟨V,T,t,K,e,hv,ht,hw,hp,hf,compile_endpoints hw hp.1 hp.2.1,hr⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Recursive Compiler Deliver
section

/-! Build the ordered extension with a fixed physical supplier. At this
interface both rectangular circuits are exposed, so either can be
substituted without changing or recharging the four basis changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model QueryPhysical
open InteractionLayerNext (Printed Installed)
open RowExtension (Book)
open InteractionLayerNext.Rows (pack)
open MainPhysical (multiplier interpret four_calls hardware clocks Ordered)
open RowRecursionPrice (Input width retained delta tolerance)
open TransformReduction (Machine)
open Direct (Enc)
open RowCut (Words)
open Tail (Body)
variable {V T : Machine} {t K e : ℕ}

def family (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ (A B : ℝ), 0 < A → ∀ {L M u s w : ℕ}, ∀ x : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    let N := multiplier K A B * L
    let z := pack N L M u s w
    let d := 2*delta L u
    let c := d+(s-u)
    let v := width M u w
    let hd : 2≤d := by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega
    let hc : 2≤c := by unfold c; omega
    let ε := tolerance A L
    let b := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V (interpret T) lib N L M u s w b rate H ε bills) ∧
      ∀ E F : Machine,
        Enc (E z) (RowRecursionChild.cap M c v) c v (by omega) ε →
        Enc (F z) (d*v) d v (by omega) ε →
        let p := program T E F z
        (Printed E → Printed F → Printed (program T E F)) ∧
        amount p ≤ amount (E z) + amount (F z) +
          3*AppendRoute.fee M + 4*b*(1+rate) + 24*b ∧
        amount (undo p) = amount p ∧
        ∀ ψ : Words (RecursiveCompiler.Labels L M u s w),
          let err := Real.exp (-A*L)*‖ψ‖
          Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) err ∧
          Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err

theorem deploy (hi : hardware V t K) (ht : Printed T) (ho : Ordered V T t K e) :
    family V T t K e := by
  intro A B ha L M u s w x hb h₇ hL N z d c v hd hc ε b H
  obtain ⟨hk,hA,hm,hs⟩ := clocks x hb K A
  have hm' : (M:ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr x.area).trans hb
  obtain ⟨lib,G,R,δ,hg,hr,hv,book,_⟩ := MainPhysical.compile_four hi ht ho A B ha x hb
  refine ⟨lib,G,R,δ,hg,hr,hv,book,?_⟩
  intro E F hE hF p
  refine ⟨program_printed ht,?_,undo_amount p,?_⟩
  · have pay := (physical ht ho hk x ha hA hm hs hg hv hm' hL 0).2.2.1
    have mid := work_bill x E F N
    unfold p program joinBody
    refine (amount_chain _ _).trans ((Nat.add_le_add le_rfl (amount_chain _ _)).trans ?_)
    unfold z b N at *
    omega
  · intro ψ err
    have hε : 0≤tolerance A L := (Real.exp_pos _).le
    have k := full_action (E:=E z) (F:=F z) ht ho hk x ha hA hm hs hg hv hm' hL hε hε ψ hE hF
    have q := mul_le_mul_of_nonneg_right (errors (A:=A) h₇) (norm_nonneg ψ)
    unfold p program z
    rw [work_eq x]
    exact ⟨k.1.weaken q,k.2.weaken q⟩

theorem supplied :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧ four_calls V T t K e ∧ family V T t K e := by
  obtain ⟨V,T,t,K,e,hv,_,hi,hp,hf,_⟩ := MainPhysical.Digital.row_supply
  exact ⟨V,T,t,K,e,hv,hp.1,hp,hf,deploy hi hp.1 hp.2.1⟩

end FourierSchur.RecursiveCompiler.Insertion

end
end
