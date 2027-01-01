import FourierSchur.Recursion.Direct
import FourierSchur.Recursion.GateReceipt
import FourierSchur.Recursion.TapePrice

-- Recursive Compiler Signature
section

/-! A width promise on the Fourier input is sufficient at each coset. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

def Action (v : ℕ) (hw : W n ≤ F.1) (η : ℝ) :=
  ∀ x y, (GateBounds.narrow Main.data n v).valid x y → ‖x‖ = 1 →
    ‖run F.2 (ReachPad hw x) - ReachPad hw y‖ ≤ η

theorem joint (hη : 0≤η) (hw : W n ≤ F.1) (hf : Action (F:=F) v hw η) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) η := by
  obtain ⟨N,c⟩ := F
  change W n ≤ N at hw
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hw
  have h : ∀ x y, (GateBounds.narrow Main.data n v).valid x y → ‖x‖ = 1 →
      ‖run c (clean (W n) b x) - clean (W n) b y‖ ≤ η := by
    intro x y hx hy
    have e := hf x y hx hy
    change ‖run c (ReachPad (Nat.le_add_right (W n) b) x) -
      ReachPad (Nat.le_add_right (W n) b) y‖ ≤ η at e
    rw [ReachPad_add] at e
    exact e
  have ht := Nat.add_le_add_left hw (t n d)
  have hu := Nat.add_le_add_left ht (u n)
  change Link ⟨_,carry (u n) (carry (t n d) c)⟩ _ _ η
  refine ⟨hu,hu,fun a => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) hη).mp
  have hi : Function.Injective (fun k : Fin (n+1) => BitCircuit.code k) :=
    BitCircuit.Encoding.inj
  have hj (k : Fin (n+1)) : Function.Injective (fun μ => BitCircuit.code (contents n d k μ)) :=
    BitCircuit.Encoding.inj.comp (contents_injective k)
  unfold keep
  rw [difference ht _ hi]
  calc
    _ ≤ ∑ k, η^2 * (∑ x, ‖(input a).val k x‖^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [difference hw _ (hj k),← SchurCode.load_norm_sq (SchurCode.code k.val d).input,
        ← norm_sq k ((input a).val k),Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [ReachPad_add,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (scaled c h _ _ (valid k (amplitudes a.val k) (support a.val k) μ)) 2
    _ = η^2 := by rw [← Finset.mul_sum,(input a).property,mul_one]

theorem execute (hη : 0≤η) (hw : W n ≤ F.1) (hf : Action (F:=F) v hw η) (d : ℕ) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) η := by
  have h := joint (d:=d) (v:=v) hη hw hf
  have he : (fun a : RectFJ.UnitVec n d v => ∑ i, a.val i • RectRegisters.dst i) =
      (fun a => onLabels (contents n d) (input a)) :=
    funext fun a => (target_amplitudes a).symm
  rw [he]
  simp only [keep,store,src,dst,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  exact h

theorem fj_action (hd : 2≤d) (hη : 0≤η) (hw : W n ≤ F.1)
    (hf : Action (F:=F) v hw η) (hc : Wiring C n d v hd δ) :
    PortAction (fj n d C F).2 (RectRegisters.src (N:=n) (v:=v) hd) RectRegisters.dst (δ+η) :=
  normalized (RectFJ.norm_src hd) RectFJ.norm_dst
    (Link.seq hc (execute (v:=v) hη hw hf d))

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Complete
section

/-! A width-restricted circuit is valid in all three positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model NandCompiler RectRegisters RectShift RectWalk
open SmallUniform (PacketBoth)
open SchurFront (variableWord)
open InteractionLayerNext (PortAction chain chain_action)
open InteractionLayerNext.Rows (directed)
variable {M N d v : ℕ} {ε δ G : ℝ} {F S C : Box}

theorem core_run (hd : 2≤d) (he : 0≤δ) {p : Parts} (h : Ready p N d v hd δ)
    (hw : W N≤F.1) (hf : Action (F:=F) v hw δ) :
    PortAction (core N d v p F).2 (fun i : Item N d v => ket i.input) (fun i => i.final hd) (7*δ) := by
  let S := fj N d p.coset F
  have y := fj_action (F:=F) (C:=p.coset) hd he hw hf h.coset
  have a := chain_action (c:=p.create) (c':=first N d v S) h.create
    (first_run (S:=S) hd (add_nonneg he he) y)
  have b := chain_action (c:=chain p.create (first N d v S)) (c':=p.hodge) a h.hodge
  have e := chain_action (c:=chain (chain p.create (first N d v S)) p.hodge)
    (c':=last N d v S p.replace) b
    (last_run (S:=S) (R:=p.replace) hd (add_nonneg he he) y h.replace)
  rw [show 0+(δ+δ)+δ+(δ+δ+(δ+δ)) = 7*δ by ring] at e
  exact e

theorem raw (hd : 2≤d) (hv : 1≤v) (he : 0≤δ) {p : Parts} (h : Ready p (d*v) d v hd δ)
    (hw : W (d*v)≤F.1) (hf : Action (F:=F) v hw δ) :
    PortAction (core (d*v) d v p F).2
      (fun q : RectEncoder.Label (d*v) d v => ket (RectEncoder.input q))
      (RectEncoder.output (by omega)) (7*δ) := by
  choose i h₁ h₂ using RectEncoder.complete (N:=d*v) rfl (by omega : 1≤d) hv
  have e := (core_run (F:=F) hd he h hw hf).reindex i
  simp only [Function.comp_def,h₁,← RectOne.final_eq hd,h₂] at e
  exact e

open RowRecursionBoundary (fit path)
open CutWidthProjection (Inputs)
variable {p : Parts}

theorem circuit_enc (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hn : 1≤d*v)
    (hδ : 0≤δ) (h : Ready p (d*v) d v hd δ) (he : Output p.change M d v (by omega))
    (hw : W (d*v)≤F.1) (hf : Action (F:=F) v hw δ) :
    Enc (circuit hm hn p F) M d v (by omega) (7*δ) := by
  have a := (raw (F:=F) hd hv hδ h hw hf).reindex (fun q : Inputs M d v => AppendPort.label (fit q))
  have b := chain_action (c:=front hm hn) (c':=core (d*v) d v p F)
    (front_run hm hn) a
  have e := chain_action (c:=chain (front hm hn) (core (d*v) d v p F))
    (c':=p.change) b he
  have eq : (fun q : Inputs M d v => InteractionLayerNext.Order.output (by omega : 1≤d) (AppendPort.label q)) =
      InteractionLayerNext.Order.column (by omega : 1≤d) 1 :=
    funext (InteractionLayerNext.Order.output_label _)
  rw [zero_add,add_zero,eq] at e
  exact Enc.of_inputs e

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Sharp
section

/-! Count every ordinary gate independently of the width and cost of the Fourier circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model NandCompiler RectRegisters RectShift
open InteractionLayerNext (PortAction chain chain_action)
open RowRecursionBoundary (fit price)
open CutWidthProjection (Inputs)
open SmallUniform (PacketBoth)
variable {X : Type} {n m M N d v k : ℕ} {δ g : ℝ}
    {x : X → Space n} {y : X → Space m}

def fixed (hm : 1≤M) (hn : 1≤d*v) (p : Parts) :=
  (front hm hn).2.length + p.create.2.length + 3*p.coset.2.length +
    p.hodge.2.length + p.replace.2.length + p.change.2.length

def ordinary (M d v : ℕ) (ε : ℝ) :=
  48+W M+2*W (d*v) + RectEncoder.fee (d*v) d v ε +
    price M (d*v) d + Supplier.fee M d

theorem direct (h : Move x y k δ) :
    ∃ C : Box, PortAction C.2 x y δ ∧ C.2.length ≤ k := by
  obtain ⟨C,hc,hl,_⟩ := Supplier.trim h
  exact ⟨C,hc,Nat.cast_le.mp hl⟩

theorem change (hm : 1≤M) (hd : 1≤d) (v : ℕ) :
    ∃ C, Output C M d v hd ∧ C.2.length ≤ price M (d*v) d + Supplier.fee M d := by
  have h := (RowRecursionBoundary.columns M v hd 1).symm.trans
    ((Hodge.ordered hm hd v).reindex AppendPort.label)
  rw [zero_add,← Nat.cast_add] at h
  exact direct h

theorem sharp (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (hδ : 0<δ) (hδ' : δ ≤ 1/10) :
    let hn : 1≤d*v := Nat.mul_pos (by omega) hv
    ∃ p : Parts, Ready p (d*v) d v hd δ ∧ Output p.change M d v (by omega) ∧ fixed hm hn p ≤ ordinary M d v (8*δ) := by
  intro hn₀
  have hn : 2 ≤ d*v := hd.trans (Nat.le_mul_of_pos_right d hv)
  obtain ⟨a,ha,ka⟩ := direct (exact_move (RectCreate.reach (N:=d*v) rfl hd hv))
  obtain ⟨b,hb,kb,wb⟩ := shorten (RectFJ.coset hn hd hδ hδ' v)
  have m := RectMiddle.implement hd hδ.le (HodgeCircuit.implement (d*v) d v rfl hd hv δ hδ hδ')
  rw [← Nat.cast_add,← Nat.cast_add] at m
  obtain ⟨c,hc,kc⟩ := direct m
  obtain ⟨r,hr,kr⟩ := direct (RectWalk.replace hd (RectReplace.physical (N:=d*v) rfl hd hv))
  obtain ⟨o,ho,ko⟩ := change hm (by omega : 1≤d) v
  have x : b.2.length ≤ SchurFront.wiringBudget (d*v) d δ := Nat.cast_le.mp kb
  have y : (front hm hn₀).2.length ≤ 48+W M+2*W (d*v) := Frames.cost hm hn₀
  refine ⟨⟨a,b,c,r,o⟩,⟨ha,hb,hc,hr⟩,ho,?_⟩
  simp only [fixed,ordinary,RectEncoder.fee,RectBudget.static,if_neg (by omega : d ≠ 1),
    RectPrecision.fee,show (8*δ)/8=δ by ring]
  omega

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Parts Price
section

/-! Compose the paid lists through every offset and reverse each inverse occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model QueryPhysical RectRegisters SchurControl SchurVariable RectFJ
open Ledger (serial spectator)
open InteractionLayerNext (chain)
open InteractionLayerNext.Rows (directed)
variable {J K N M d v : ℕ} {H : ℝ} {lib : Library} {F : Box}

theorem pay (hm : 1≤M) (hn : 1≤d*v) (p : Parts) (h : RowExtension.Paid lib F.2 J K H) :
    RowExtension.Paid lib (circuit hm hn p F).2 (fixed hm hn p + 3*J) (3*K) H := by
  let n := d*v
  let T := fj n d p.coset F
  let a := first n d v T
  let b := column n d T
  let c := leave (tag n d v) b
  let e := directed b true
  let f := front hm hn
  have ht := serial (x:=p.coset) (y:=call n d F) (RowExtension.Paid.gates lib p.coset.2 H)
    (spectator (x:=leave (t n d) F) (spectator (x:=F) h (t n d)) (u n))
  have ha := spectator (x:=directed T true) ht.dagger (tag n d v)
  have hb := spectator (x:=T) ht (A n d)
  have hc := spectator (x:=b) hb (tag n d v)
  have hx := serial (x:=p.create) (y:=a) (RowExtension.Paid.gates lib p.create.2 H) ha
  have hy := serial (x:=chain p.create a) (y:=p.hodge) hx (RowExtension.Paid.gates lib p.hodge.2 H)
  have hz := serial (x:=c) (y:=p.replace) hc (RowExtension.Paid.gates lib p.replace.2 H)
  have hs := serial (x:=chain c p.replace) (y:=e) hz hb.dagger
  have hu := serial (x:=chain (chain p.create a) p.hodge) (y:=last n d v T p.replace) hy hs
  have hw := serial (x:=f) (y:=core n d v p F) (RowExtension.Paid.gates lib f.2 H) hu
  have hw' := serial (x:=chain f (core n d v p F)) (y:=p.change) hw (RowExtension.Paid.gates lib p.change.2 H)
  convert hw' using 1 <;> first | rfl | (simp only [fixed,f,Nat.zero_add,Nat.add_zero]; omega)

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Rectangle
section

/-! Prepare the ordinary gates once. Supply any width-restricted Fourier
circuit afterwards, retaining both its ordinary and tensor cost. -/
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model QueryPhysical RectRegisters
variable {M d v w : ℕ} {ε g : ℝ}

def Valid (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (ε : ℝ) (p : Parts) : Prop :=
  let hn : 1≤d*v := Nat.mul_pos (by omega) hv
  fixed hm hn p ≤ ordinary M d v ε ∧
  ∀ F : Box, ∀ hw : W (d*v) ≤ F.1, Action (F:=F) v hw (ε/8) →
    let E := circuit hm hn p F
    Enc E M d v (by omega) ε ∧ E.2.length = fixed hm hn p + 3*F.2.length ∧
    ∀ lib J K H, RowExtension.Paid lib F.2 J K H →
      RowExtension.Paid lib E.2 (ordinary M d v ε + 3*J) (3*K) H

theorem enc_up {E : Box} {hd : 1≤d} (a : Enc E M d v hd (7*(ε/8))) (h : 0<ε) :
    Enc E M d v hd ε := by
  obtain ⟨i,j,r⟩ := a
  refine ⟨i,j,?_⟩
  intro I inst f c
  exact ⟨(r I f c).1,(r I f c).2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

theorem prepare (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hε : 0<ε) (he : ε/8≤1/10) :
    ∃ p : Parts, Valid hm hd hv ε p := by
  obtain ⟨p,r,o,hp⟩ := sharp hm hd hv (by positivity : 0<ε/8) he
  rw [show 8*(ε/8)=ε by ring] at hp
  have hn : 1≤d*v := Nat.mul_pos (by omega) hv
  refine ⟨p,?_⟩
  unfold Valid
  refine ⟨hp,?_⟩
  intro F hw hf
  dsimp only
  refine ⟨?_,triple hm hn p F,fun lib J K H h => (pay (F:=F) hm hn p h).relax (Nat.add_le_add_right hp _)⟩
  exact enc_up (Restricted.circuit_enc (F:=F) (p:=p) hm hd hv hn (by positivity : 0≤ε/8) r o hw hf) hε

theorem narrow (h : (GateBounds.narrow Main.data (d*v) w).has g (ε/80))
    (hvw : v ≤ w) (he : 0<ε) :
    ∃ F : Box, (F.2.length:ℝ) ≤ g ∧ ∃ hw : W (d*v) ≤ F.1, Action (F:=F) v hw (ε/8) := by
  obtain ⟨b,c,hc,a⟩ := RowRecursionBoundary.narrow_to_boundary hvw h
  let C : Circuit (W (d*v)+b) := c
  refine ⟨⟨_,C⟩,hc,Nat.le_add_right (W (d*v)) b,?_⟩
  intro x y hxy hx
  change ‖run C (ReachPad (Nat.le_add_right (W (d*v)) b) x) -
    ReachPad (Nat.le_add_right (W (d*v)) b) y‖ ≤ ε/8
  rw [ReachPad_add]
  exact (a x y hxy hx).trans (by linarith)

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end
