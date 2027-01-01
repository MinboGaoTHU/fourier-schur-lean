import FourierSchur.Recursion.Direct
import FourierSchur.Recursion.Price
import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.CircuitAssembly.PhysicalRowSupply

-- Recursive Compiler Gate Receipt
section

/-! Count the actual Fourier occurrences of the boundary circuit.
The auxiliary wires are paid at each occurrence, including spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit
open Model RectRegisters
open InteractionLayerNext (chain chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open SchurControl SchurVariable RectFJ
variable {M d v : ℕ} {δ : ℝ}

theorem triple (hm : 1≤M) (hn : 1≤d*v) (p : Parts) (F : Box) :
    (circuit hm hn p F).2.length =
      (front hm hn).2.length + p.create.2.length + 3*p.coset.2.length +
      p.hodge.2.length + p.replace.2.length + p.change.2.length + 3*F.2.length := by
  simp only [circuit,core,join,first,last,column,fj,call,chain_length,leave_length,
    directed,if_true,dagger_cost]
  omega

def overhead (M d v : ℕ) (δ : ℝ) :=
  let n := d*v
  48+W M+2*W n+6*Frames.room M n+
    prepareBill n d v+3*cosetBill n d δ+middleBill n d v δ+replaceBill n d v+changeBill M d v+
    6*(2*tag n d v + 2*A n d + 3*(u n + t n d))

theorem cost (hm : 1≤M) (hn : 1≤d*v) {p : Parts} (hp : Paid p M d v δ) (F : Box) :
    amount (circuit hm hn p F) ≤ overhead M d v δ + 3*amount F := by
  have a := Frames.cost hm hn
  have b : (front hm hn).2.length ≤ 48+W M+2*W (d*v) := a
  have c := hp.create
  have g := hp.coset
  have h := hp.hodge
  have r := hp.replace
  have x := hp.change
  unfold bill at c g h r x
  rw [amount,triple]
  simp only [circuit,core,join,first,last,column,fj,call,chain_width,leave,
    directed,if_true,overhead,amount]
  change (front hm hn).2.length + _ + _ + _ + _ + _ + _ +
    6 * max (max (Frames.room M (d*v)) _) _ ≤ _
  omega

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Boundary Supply
section

/-! The boundary uses three occurrences of a single Fourier device.
Its direct realization needs no hypothesis about recursive encoders. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit
open Model SmallUniform
open RowRecursionPrice (tolerance)
open RectRegisters (W)
variable {M L d v : ℕ} {A ε : ℝ}

def device (n : ℕ) (δ : ℝ) : Box :=
  ⟨rawWidth (baseCall n δ),rawCapacity (baseCall n δ)⟩

theorem divide (ha : 0<A) (hL : 7≤(L:ℝ)) :
    0<tolerance A L/7 ∧ tolerance A L/7≤1/10 := by
  have hp : 8≤Real.exp (((A+1)*L)) := by
    nlinarith [Real.add_one_le_exp ((A+1)*L)]
  unfold tolerance
  rw [Real.exp_neg]
  exact ⟨by positivity,by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) hp
    rw [one_div,one_div] at h
    linarith⟩

theorem obtain_encoder (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (hε : 0<ε/7) (he : ε/7≤1/10) :
    let hn : 1≤d*v := Nat.mul_pos (by omega) hv
    ∃ p : Parts, Paid p M d v (ε/7) ∧
      ∀ F : Box, ∀ g : ℝ, ∀ hw : W (d*v) ≤ F.1, PacketBoth hw F.2 g (ε/7) →
        let c := circuit hm hn p F
        Enc c M d v (by omega) ε ∧
        amount c ≤ overhead M d v (ε/7) + 3*amount F ∧
        c.2.length = (front hm hn).2.length + p.create.2.length + 3*p.coset.2.length +
          p.hodge.2.length + p.replace.2.length + p.change.2.length + 3*F.2.length := by
  intro hn
  obtain ⟨p,hp,u⟩ := exists_parts hm hd hv hε he
  refine ⟨p,hp,?_⟩
  intro F g hw hf c
  have good := (u F g hw hf).1
  rw [show 7*(ε/7)=ε by ring] at good
  exact ⟨good,cost hm hn hp F,triple hm hn p F⟩

theorem realized (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (hε : 0<ε/7) (he : ε/7≤1/10) :
    let hn : 1≤d*v := Nat.mul_pos (by omega) hv
    let F := device (d*v) (ε/7)
    ∃ p : Parts, Paid p M d v (ε/7) ∧
      let c := circuit hm hn p F
      Enc c M d v (by omega) ε ∧
      amount c ≤ overhead M d v (ε/7)+3*amount F ∧
      c.2.length = (front hm hn).2.length + p.create.2.length + 3*p.coset.2.length +
        p.hodge.2.length + p.replace.2.length + p.change.2.length + 3*F.2.length := by
  intro hn F
  obtain ⟨p,hp,u⟩ := obtain_encoder hm hd hv hε he
  obtain ⟨_,_,C,_,k,hk⟩ := coherent_direct
  have hh : 2≤d*v := hd.trans (Nat.le_mul_of_pos_right d hv)
  exact ⟨p,hp,u F _ (baseFit _ _) (hk _ _ hh hε he)⟩

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Substitute
section

/-! An actual realization of both rectangles. Only the small rectangle
is counted against the boundary budget. The larger one is supplied
separately, and may be replaced by a recursive encoder at the same port. -/
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open Direct (Enc)
open Direct.Explicit (Parts Paid Box front circuit overhead device)
open RowRecursionPrice (Input tolerance delta retained width)
open RowRecursionChild (cap)
variable {L M u s w d h v n : ℕ} {A ε : ℝ}

structure Receipt (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (ε : ℝ) (E : Box) : Prop where
  encoder : Enc E M d v (by omega) ε
  charge : amount E ≤ overhead M d v (ε/7)+3*amount (Direct.Explicit.device (d*v) (ε/7))
  witness :
    let hn : 1≤d*v := Nat.mul_pos (by omega) hv
    let F := Direct.Explicit.device (d*v) (ε/7)
    ∃ p : Parts, Paid p M d v (ε/7) ∧ E = circuit hm hn p F ∧
      E.2.length = (front hm hn).2.length + p.create.2.length + 3*p.coset.2.length +
        p.hodge.2.length + p.replace.2.length + p.change.2.length + 3*F.2.length

theorem receipt (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (ha : 0<A) (hL : 7≤(L:ℝ)) :
    ∃ E : Box, Receipt hm hd hv (tolerance A L) E := by
  obtain ⟨f,g⟩ := Direct.Explicit.divide ha hL
  obtain ⟨p,hp,a,b,c⟩ := Direct.Explicit.realized (ε:=tolerance A L) hm hd hv f g
  exact ⟨_,a,b,p,hp,rfl,c⟩

theorem both (x : Input L M u s w) (ha : 0<A) (hL : 7≤(L:ℝ)) :
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let hc : 2≤d+(s-u) := by omega
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hv := (RowRecursionPrice.width_ok x).1
    let hb := (RowRecursionPrice.boundary_ok x).1
    let hj : 1≤RowRecursionChild.cap M (d+(s-u)) v := le_min hm (Nat.mul_pos (by omega) hv)
    ∃ E F : Box, Receipt hj hc hv (tolerance A L) E ∧
      Receipt (show 1≤d*v from hb) hd hv (tolerance A L) F ∧
      L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧ (d+(s-u))*v≤6*M := by
  intro d v hd hc hm hv hb hj
  obtain ⟨E,hE⟩ := receipt hj hc hv ha hL
  obtain ⟨F,hF⟩ := receipt (show 1≤d*v from hb) hd hv ha hL
  have b : L^5*(d*v) ≤ 12*M := (RowRecursionPrice.boundary_ok x).2.1
  have k : u*v ≤ 3*M := (RowRecursionPrice.width_ok x).2.2
  have h := x.upper
  have g : d≤u := by have := (RowRecursionPrice.cut_ok x).2.2.1; unfold d; omega
  refine ⟨E,F,hE,hF,?_,(RowRecursionPrice.width_ok x).2.1,(RowRecursionPrice.boundary_ok x).2.2,?_⟩
  · rw [Nat.mul_left_comm]
    omega
  · have a := Nat.mul_le_mul_right v (show d+(s-u) ≤ 2*u by omega)
    rw [Nat.mul_assoc] at a
    omega

end FourierSchur.RecursiveCompiler.Insertion

end
end
