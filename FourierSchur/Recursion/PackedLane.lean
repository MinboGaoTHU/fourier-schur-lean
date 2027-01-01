import FourierSchur.Recursion.RowBounds
import FourierSchur.Recursion.RecursiveTransformFrontOrder

-- Recursive Compiler Packed Lane
section

/-! A packed spectator for the coset call. The chosen enumeration of
function coordinates never appears in the circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

open LabelConversion (Packed)
open RecursiveTransform.Front (span)
open InteractionLayerNext.Order (wordSize wordOrder)
open PulseRoutePlace (transport transport_ket)
open SchurFront (VariableInput)
open Restricted (Action)

abbrev keySize (n d : ℕ) := n * Nat.clog 2 (d+n)

def useKey (n d : ℕ) (F : Box) := leave (u n) (leave (keySize n d) F)

def key (k : Fin (n+1)) (μ : Sorted k d) : Bits (keySize n d) :=
  BitCircuit.code (Packed.mk (contents n d k μ))

theorem key_injective (k : Fin (n+1)) : Function.Injective (key (d:=d) k) := by
  intro x y h
  have e : Packed.mk (contents n d k x) = Packed.mk (contents n d k y) := BitCircuit.Encoding.inj h
  exact contents_injective k (congrArg Packed.data e)

def lanes (a : VariableInput n d)
    (f : ∀ k : Fin (n+1), (Word k.val d → ℂ) → Sorted k d → Space (W n)) :=
  store (fun k : Fin (n+1) => BitCircuit.code k)
    (fun k => store (key k) (f k (a.val k)))

theorem joint (hη : 0≤η) (hw : W n ≤ F.1) (hf : Restricted.Action (F:=F) v hw η) :
    Link (useKey n d F) (fun a : RectFJ.UnitVec n d v => lanes (input a) src)
      (fun a => lanes (input a) dst) η := by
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
  have ht := Nat.add_le_add_left hw (keySize n d)
  have hu := Nat.add_le_add_left ht (u n)
  change Link ⟨_,carry (u n) (carry (keySize n d) c)⟩ _ _ η
  refine ⟨hu,hu,fun a => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) hη).mp
  have hi : Function.Injective (fun k : Fin (n+1) => BitCircuit.code k) :=
    BitCircuit.Encoding.inj
  have hj (k : Fin (n+1)) := key_injective (d:=d) k
  unfold lanes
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

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Exit
section

/-! Packed output on the computational label side of the coherent
Fourier transformation. Reindex only in the semantic statement. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

open LabelConversion (Packed)
open RecursiveTransform.Front (span)
open InteractionLayerNext.Order (wordSize wordOrder)
open PulseRoutePlace (transport transport_ket)
open SchurFront (VariableInput)
open Restricted (Action)

open RecursiveTransform.Front (framed target stack_join packed)
open InteractionLayerNext.Slot (rowOrder)

def basis (hd : 2≤d) (i : RectRegisters.Branch n d v) :=
  PulseRoutePlace.transport (wordOrder n d).symm (RectRegisters.src hd i)
def image (i : RectRegisters.Branch n d v) :=
  PulseRoutePlace.transport (target n d).symm (RectRegisters.dst i)

theorem tags (k : Fin (n+1)) (μ : Sorted k d) (x : Bits (W n)) :
    NandCompiler.join (BitCircuit.code k) (NandCompiler.join (BitCircuit.code (contents n d k μ)) x) ∘ target n d =
      NandCompiler.join (BitCircuit.code k) (NandCompiler.join (key k μ) x) := by
  rw [target,stack_join,stack_join,packed]
  rfl

theorem inbound (a : VariableInput n d) : lanes a src = framed a := by
  simp only [lanes,store,src,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem outbound (a : RectFJ.UnitVec n d v) : lanes (input a) dst = ∑ i, a.val i • image i := by
  unfold image
  rw [← Finset.sum_congr rfl (fun i _ =>
    map_smul (PulseRoutePlace.transport (target n d).symm) (a.val i) (RectRegisters.dst i)),← map_sum,
    ← target_amplitudes]
  simp only [lanes,store,dst,onLabels,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn,
    transport_ket,Equiv.symm_symm,tags]
  rfl

theorem execute (hη : 0≤η) (hw : W n ≤ F.1) (hf : Restricted.Action (F:=F) v hw η) (d : ℕ) :
    Link (useKey n d F) (fun a : RectFJ.UnitVec n d v => framed (input a))
      (fun a => ∑ i, a.val i • image i) η := by
  have h := joint (d:=d) hη hw hf
  simp only [inbound,outbound] at h
  exact h

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Action
section

/-! The coset circuit and the Fourier gate list act directly on
packed words. The endpoint uses the physical output label order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

open LabelConversion (Packed)
open RecursiveTransform.Front (span)
open InteractionLayerNext.Order (wordSize wordOrder)
open PulseRoutePlace (transport transport_ket)
open SchurFront (VariableInput)
open Restricted (Action)

open RecursiveTransform.Front (framed target stack_join packed)
open InteractionLayerNext.Slot (rowOrder)

open RecursiveTransform.Front (Physical source source_eq)
open InteractionLayerNext (Printed)
open EffectiveLibraryBits SmallUniform

def applyFourier (n d : ℕ) (C F : Box) := chain C (useKey n d F)

theorem before (hd : 2≤d) (x : RectRegisters.Branch n d v → ℂ) :
    ‖∑ i, x i • basis hd i‖^2 = ∑ i, ‖x i‖^2 := by
  have h := norm_src hd x
  rw [← (PulseRoutePlace.transport (wordOrder n d).symm).norm_map] at h
  simp only [map_sum,map_smul] at h
  exact h

theorem after (x : RectRegisters.Branch n d v → ℂ) :
    ‖∑ i, x i • image i‖^2 = ∑ i, ‖x i‖^2 := by
  have h := norm_dst x
  rw [← (PulseRoutePlace.transport (target n d).symm).norm_map] at h
  simp only [map_sum,map_smul] at h
  exact h

theorem apply_action (hd : 2≤d) (hc : Physical C n d hd δ)
    (hη : 0≤η) (hw : W n ≤ F.1) (hf : Restricted.Action (F:=F) v hw η) :
    PortAction (applyFourier n d C F).2 (basis (n:=n) (v:=v) hd) image (δ+η) := by
  obtain ⟨a,b,h⟩ := hc
  have g : Link C (fun x : RectFJ.UnitVec n d v => ∑ i, x.val i • basis hd i)
      (fun x => framed (input x)) δ := by
    refine ⟨a,b,?_⟩
    intro x
    have e := source_eq hd x
    simp only [map_sum,map_smul] at e
    dsimp only [basis]
    rw [e]
    exact h _
  exact normalized (before hd) after (g.seq (Lane.execute hη hw hf d))

theorem apply_print {N D : ℕ → ℕ} {V U : ℕ → Box} (hn : Fast N) (hd : Fast D)
    (hv : Printed V) (hu : Printed U) :
    Printed (fun i => applyFourier (N i) (D i) (V i) (U i)) :=
  InteractionLayerNext.chain_printed hv (leave_printed (RowRecursionPrint.bits_fast hn)
    (leave_printed (nprod hn (RowRecursionPrint.digit_fast (nplus hd hn))) hu))

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed End
section

/-! The surviving two columns are already in output order. No final
wire permutation is used or billed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model NandCompiler Tableaux
open RectRegisters (Item Branch)
open RectWalk (Keys branch amp columns)
open RectMiddle (front_sum front_smul)
open RectShift (front_ket)
open PulseRoutePlace (transport_ket)
open RecursiveTransform.Front (stack_join)
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (wordOrder wordSize order pairSize)
open InteractionLayerNext.Slot (stack)
variable {n d v : ℕ} {S : Box} {ε : ℝ}

theorem spectator {a b c e : ℕ} (f : Fin a ≃ Fin b) (g : Fin c ≃ Fin e)
    (x : Bits b) (y : Space e) :
    PulseRoutePlace.transport (stack f g).symm (RectShift.front x y) =
      RectShift.front (x ∘ f) (PulseRoutePlace.transport g.symm y) := by
  rw [← NandCompiler.expand y]
  simp only [front_sum,front_smul,front_ket,map_sum,map_smul,transport_ket,
    Equiv.symm_symm,stack_join]

def pairVector (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :=
  PulseRoutePlace.transport (order n d).symm (columns hd i T)

def badge (hd : 2≤d) (i : Item n d v) (a : Keys i) :=
  SchurFront.variableWord hd i.l a.1 ∘ wordOrder n d

def projection (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :=
  ∑ a : Keys i, amp i a • RectShift.front (badge hd i a) (image (branch i T a))

theorem expand (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :
    ∑ a : Keys i, amp i a • RectShift.front (badge hd i a) (basis hd (branch i T a)) =
      pairVector hd i T := by
  rw [pairVector,← RectWalk.expand]
  simp only [order,map_sum,map_smul,badge,basis]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply congrArg (fun y => amp i a • y)
  exact (spectator (wordOrder n d) (wordOrder n d)
    (SchurFront.variableWord hd i.l a.1) (RectRegisters.src hd (branch i T a))).symm

def withWord (n d : ℕ) (S : Box) := leave (wordSize n d) S

theorem apply_column (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (basis (n:=n) (v:=v) hd) image ε)
    (T : ∀ i : Item n d v, SYT i.r) :
    PortAction (withWord n d S).2 (fun i => pairVector hd i (T i)) (fun i => projection hd i (T i)) ε := by
  let e := fun q : Σ i : Item n d v, Keys i => branch q.1 (T q.1) q.2
  have g := (h.reindex e).carry he (fun q => badge hd q.1 q.2)
  have t := g.superpose (Y:=Item n d v) (J:=Keys) (fun i a => ⟨i,a⟩) amp
  simp only [Function.comp_apply,e,expand] at t
  exact t

theorem final (hd : 2≤d) (hv : 1≤v)
    (g : PortAction S.2 (fun i : Item (d*v) d v => ket i.input)
      (fun i => pairVector hd i i.Q) ε) :
    Enc S (d*v) d v (by omega) ε := by
  choose i h₁ h₂ using RectEncoder.complete (N:=d*v) rfl (by omega : 1≤d) hv
  have e := g.reindex i
  change PortAction S.2 (fun q => ket (i q).input)
    (fun q => PulseRoutePlace.transport (order (d*v) d).symm ((i q).final hd)) ε at e
  simp only [h₁,← RectOne.final_eq hd,h₂,InteractionLayerNext.Order.output_eq] at e
  exact e

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end
