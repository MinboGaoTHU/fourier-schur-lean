import FourierSchur.Recursion.SwapCore

-- Recursive Compiler Swap Device
section

/-! The reversible exchange uses one compute and one uncompute.
Both appear in a single printed circuit, with a definite gate count. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}
open Direct.Explicit (Box)
open InteractionLayerNext (Printed)

def device (hn : 1≤n) (d : ℕ) : Box :=
  ⟨bridgeRoom (send hn d) (undo hn d),codec (send hn d) (undo hn d)⟩

theorem printed (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    Printed (fun q => device (hn q) (g q)) := by
  have p := codec_print (full_fast hf hg) (size_fast hf hg)
    (send_print hf hg hn) (undo_print hf hg hn)
  exact ⟨bridgeRoom_fast (full_fast hf hg) (size_fast hf hg)
    (send_print hf hg hn) (undo_print hf hg hn),p,TMAdjoint.uniform_dagger p⟩

theorem widths (hn : 1≤n) (d : ℕ) : full n d ≤ (device hn d).1 ∧ size n d ≤ (device hn d).1 :=
  ⟨(Nat.le_add_right _ _).trans (bridgeSpan (send hn d) (undo hn d)),
    (Nat.le_add_left _ _).trans (bridgeSpan (send hn d) (undo hn d))⟩

theorem step (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v)
    (X : Bits (wordSize n d)) (L : Bits (bits n)) (R : Bits (tall n d)) :
    run (device hn d).2 (ReachPad (widths hn d).1 (ket (fromC x X L R))) =
      ReachPad (widths hn d).2 (ket (toQ x X L R)) :=
  codec_run (send_run hn x) (undo_run hn h hd hv x)

theorem dimensions (hn : 1≤n) (hd : d≤n) :
    size n d ≤ 10*Grid.scale n ∧ full n d ≤ 15*Grid.scale n := by
  have t : bits n+1 ≤ (bits n+1)^3 := Nat.le_self_pow (by decide) _
  have a : n*bits n ≤ Grid.scale n := Nat.mul_le_mul_left _ ((Nat.le_succ _).trans t)
  have b := (Nat.le_mul_of_pos_left _ hn).trans a
  have c : n*Nat.clog 2 d ≤ Grid.scale n :=
    (Nat.mul_le_mul_left n (Nat.clog_mono_right 2 (hd.trans (Nat.le_succ _)))).trans a
  have e : n*Nat.clog 2 (d+n) ≤ Grid.scale n :=
    Nat.mul_le_mul_left _ (((Nat.clog_mono_right 2
      (show d+n ≤ n+n+1 by omega)).trans (Grid.twice n)).trans t)
  have w := (Top.dimensions hn hd).1
  have f : size n d ≤ 10*Grid.scale n := by
    change bits n+n*Nat.clog 2 d+(bits n+(n*Nat.clog 2 (d+n)+W n)) ≤ _
    omega
  exact ⟨f,show W n+size n d ≤ _ by omega⟩

theorem cost (hn : 2≤n) (hd : d≤n) :
    let c := device (n:=n) (by omega) d
    c.1+c.2.length ≤ 16000*Grid.scale n := by
  have a : 1≤n := by omega
  obtain ⟨b,c⟩ := dimensions a hd
  have t := (Grid.basics n).1
  have u : Top.fee n ≤ 1168*Grid.scale n := by
    have w := Grid.cost hn
    have e := (Top.dimensions a hd).2.2
    unfold Top.fee
    omega
  have g : (device a d).2.length ≤ 12*(0+Top.fee n)+full n d+2*size n d :=
    codec_fee (send a d) (undo a d)
  change full n d+size n d+0+Top.fee n+3+(device a d).2.length ≤ _
  omega

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Columns
section

/-! The physical spectators in a canonical-basis expansion agree
on both sides. Only the last tableau of each packet varies. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open NandCompiler (ket join)
open Tableaux (SYT)
open RectWalk (Keys amp branch)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open BitCircuit (code)
open LabelConversion (Packed)
open RecursiveTransform.Front (target packed stack_join)
open PulseRoutePlace (transport_ket)
open Direct.Explicit (Box)
open Direct.Explicit.Lane (badge projection Transfer)
open InteractionLayerNext (PortAction Printed)

def mu (i : Item n d v) (a : Keys i) := (SchurBasis.μ a.2).val
def contents (i : Item n d v) (a : Keys i) :=
  code (Packed.mk (RectRegisters.pad i.l (mu i a)))
def coords (i : Item n d v) (U T : SYT i.r) :=
  (FourierCode.code n).output ⟨i.l,i.r,U,T⟩
def coeff (i : Item n d v) (a : Keys i) (U : SYT i.r) : ℂ :=
  (Canonical.vectors i.r a.2).coeff U

theorem record (i : Item n d v) (a : Keys i) (U T : SYT i.r) :
    RectRegisters.fj i.l (mu i a) U T ∘ target n d =
      join (code i.l) (join (contents i a) (coords i U T)) := by
  simp only [RectRegisters.fj,target,stack_join]
  erw [packed (RectRegisters.pad i.l (mu i a))]
  rfl

theorem expand (i : Item n d v) (a : Keys i) (T : SYT i.r) :
    Direct.Explicit.Lane.image (branch i T a) =
      ∑ U : SYT i.r, coeff i a U • ket (join (code i.l) (join (contents i a) (coords i U T))) := by
  simp only [Direct.Explicit.Lane.image,RectRegisters.dst,branch,RectRegisters.image,
    map_sum,map_smul,transport_ket,Equiv.symm_symm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← record]
  rfl

theorem columns (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :
    projection hd i T =
      ∑ a : Keys i, amp i a • ∑ U : SYT i.r, coeff i a U •
        ket (body n d (badge hd i a) (code i.l) (contents i a) (coords i U T)) := by
  simp only [projection,expand,front_sum,front_smul,front_ket,body]

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Superpose
section

/-! The change of tableau is exact on the whole encoded subspace.
Repeated indices and arbitrary external linear combinations are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open NandCompiler (ket join)
open Tableaux (SYT)
open RectWalk (Keys amp branch)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open BitCircuit (code)
open LabelConversion (Packed)
open RecursiveTransform.Front (target packed stack_join)
open PulseRoutePlace (transport_ket)
open Direct.Explicit (Box)
open Direct.Explicit.Lane (badge projection Transfer)
open InteractionLayerNext (PortAction Printed)

theorem change (hn : 1≤n) (h : n=d*v) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) :
    run (device hn d).2 (ReachPad (widths hn d).1
      (RectShift.front i.copyQ (projection hd i i.L.C))) =
    ReachPad (widths hn d).2 (projection hd i i.Q) := by
  rw [columns,columns]
  simp only [front_sum,front_smul,front_ket,map_sum,map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply congrArg (fun z => amp i a • z)
  refine Finset.sum_congr rfl fun U _ => ?_
  apply congrArg (fun z => coeff i a U • z)
  exact step hn h hd' hv ⟨i,a.1,mu i a,U⟩ (badge hd i a) (code i.l) (contents i a)

theorem transfer (hn : 1≤n) (h : n=d*v) (hd : 2≤d) (hd' : d≤n) (hv : v≤n) :
    Transfer (device hn d) n d v hd :=
  PortAction.of_exact (widths hn d).1 (widths hn d).2 (change hn h hd hd' hv)

end FourierSchur.RecursiveCompiler.Exchange

end
end
