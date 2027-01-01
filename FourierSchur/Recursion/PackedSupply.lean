import FourierSchur.Recursion.PackedLane
import FourierSchur.Uniformity.BranchBchRate

-- Recursive Compiler Packed Supply
section

/-! Use an integer denominator determined by the shared precision.
Both physical blocks are printed on the same binary key. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform A2TM EffectiveLibraryBits
open RecursiveTransform.Front (ordinary ordinary_print ordinary_actual ordinary_fee)
open InteractionLayerNext (Printed PortAction)
open RowRecursionPrice (tolerance)
variable {n d N L v : ℕ} {A : ℝ}

def denominator (N : ℕ) := 2^(2*N+3)
theorem denom_pos (N : ℕ) : 0<denominator N := by unfold denominator; positivity

theorem denom_fast {f : ℕ → ℕ} (hf : Small f) :
    Fast (fun z => denominator (f z)) :=
  A2TMSqrt.power (((Small.const 2).mul hf).add (Small.const 3))

theorem enough (h : (A+1)*L≤N) : 1/(denominator N:ℝ) ≤ tolerance A L/8 := by
  have hx : Real.exp ((A+1)*L) ≤ (2:ℝ)^(2*N) := by
    apply (Real.exp_le_exp.mpr h).trans
    rw [pow_mul,← mul_one (N:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  rw [tolerance,Real.exp_neg,← one_div,div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [denominator,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact mul_le_mul_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 8) |>.trans_eq (by norm_num)

def ready (hn : 2≤n) (hd : 2≤d) (N : ℕ) :=
  applyFourier n d (ordinary hn hd (denominator N)) (Binary.callAt N n)

theorem ready_print {f g h : ℕ → ℕ} (hf : Fast f) (hg : Fast g) (hp : Small h)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    Printed (fun i => ready (hn i) (hd i) (h i)) :=
  apply_print hf hg (ordinary_print hf hg (denom_fast hp) hn hd)
    (Binary.callAt_print hp.binary hf)

theorem ready_port (hn : 2≤n) (hd : 2≤d) (h : (A+1)*L≤N) (v : ℕ) :
    PortAction (ready hn hd N).2 (basis (n:=n) (v:=v) hd) image
      (1/(denominator N:ℝ) + tolerance A L/8) := by
  obtain ⟨hw,hf⟩ := Binary.action h n v
  exact apply_action (C:=ordinary hn hd (denominator N)) (F:=Binary.callAt N n) hd
    (ordinary_actual hn hd (denom_pos _)) (by unfold tolerance; positivity) hw hf

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Cost
section

/-! The coset work is linear in capacity with a fifth power of the
precision clock. The Fourier list is counted separately and exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform
open RecursiveTransform.Front (ordinary ordinary_fee)
open InteractionLayerNext (chain_length)
open RowRecursionPrint (bits)
variable {n d N L : ℕ} {A : ℝ}

theorem clock_size (h : (n:ℝ) ≤ Real.exp N) (hd : d ≤ n) :
    bits n ≤ 2*N+1 ∧ bits (d+n) ≤ 2*N+2 ∧ bits (denominator N) ≤ 2*N+4 := by
  have t : n ≤ 2^(2*N) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    apply h.trans
    rw [← mul_one (N:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have a : 0 < 2^(2*N) := by positivity
  have b : 0 < 2^(2*N+3) := by positivity
  simp only [bits,Nat.clog_le_iff_le_pow (by decide : 1<2)]
  refine ⟨?_,?_,?_⟩
  · rw [pow_succ]; omega
  · rw [pow_succ,pow_succ]; omega
  · unfold denominator; rw [show 2*N+4=(2*N+3)+1 by omega,pow_succ 2 (2*N+3)]; omega

theorem scale (h : (n:ℝ) ≤ Real.exp N) (hd : d≤n) :
    cosetFrontScale n (d+n) (denominator N) ≤ 4*6^4 * n * (N+1)^5 := by
  obtain ⟨a,b,c⟩ := clock_size h hd
  change n*(bits (d+n)+bits n+1)*(bits n+bits (denominator N)+1)^4 ≤ _
  calc
    _ ≤ n*(4*(N+1))*(6*(N+1))^4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

theorem cost (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n) :
    (ready hn hd N).2.length ≤
      163000000*(4*6^4*n*(N+1)^5) + (Binary.callAt N n).2.length := by
  simp only [ready,applyFourier,chain_length,useKey,leave_length]
  exact Nat.add_le_add_right ((Nat.le_add_left _ _).trans
    ((ordinary_fee hn hd _).trans (Nat.mul_le_mul_left _ (scale h hs)))) _

theorem defect (h : (A+1)*L≤N) :
    1/(denominator N:ℝ) + RowRecursionPrice.tolerance A L/8 ≤ RowRecursionPrice.tolerance A L/4 := by
  linarith [enough h]

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Stages
section

/-! Retain just the Q record between the two column calls. The
canonical tableau can be recovered from the Q record. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model NandCompiler
open RectRegisters (W Item)
open RectShift (front front_ket)
open InteractionLayerNext (PortAction chain chain_action Printed chain_printed)
open InteractionLayerNext.Rows (directed)
open RowRecursionPrice (tolerance)
variable {n d v N L : ℕ} {S R : Box} {ε δ A : ℝ}
open RectWalk (top top_dst)
open RecursiveTransform.Front (target)
open PulseRoutePlace (transport_ket)

def start (i : Item n d v) := ket (NandCompiler.join i.copyQ (i.first ∘ target n d))
def upper (hd : 2≤d) (i : Item n d v) := RectShift.front i.copyQ (basis hd (top i))
def lower (hd : 2≤d) (i : Item n d v) := RectShift.front i.copyQ (pairVector hd i i.L.C)

def unpack (n : ℕ) (S : Box) := leave (W n) (directed S true)
def finish (n d : ℕ) (S R : Box) :=
  chain (chain (leave (W n) (withWord n d S)) R) (directed (withWord n d S) true)

def Transfer (R : Box) (n d v : ℕ) (hd : 2≤d) :=
  PortAction R.2 (fun i : Item n d v => RectShift.front i.copyQ (projection hd i i.L.C))
    (fun i => projection hd i i.Q) 0

theorem unpack_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (basis (n:=n) (v:=v) hd) image ε) :
    PortAction (unpack n S).2 start (upper (n:=n) (v:=v) hd) ε := by
  have t := (h.symm.reindex top).carry he Item.copyQ
  simp only [Function.comp_apply,image,RectRegisters.dst,top,top_dst,transport_ket,
    Equiv.symm_symm,front_ket] at t
  exact t

theorem finish_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (basis (n:=n) (v:=v) hd) image ε) (r : Transfer R n d v hd) :
    PortAction (finish n d S R).2 (lower (n:=n) (v:=v) hd)
      (fun i => pairVector hd i i.Q) (ε+ε) := by
  have a := (apply_column (S:=S) hd he h (fun i => i.L.C)).carry he Item.copyQ
  have b := (apply_column (S:=S) hd he h (fun i => i.Q)).symm
  have t := chain_action (c:=chain (leave (W n) (withWord n d S)) R)
    (c':=directed (withWord n d S) true)
    (chain_action (c:=leave (W n) (withWord n d S)) (c':=R) a r) b
  rw [add_zero] at t
  exact t

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Three
section

/-! The same runtime Fourier program is used three times. The sum of
the three coset errors, the three Fourier errors and the exterior-power
error fits in the tolerance of a single boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model NandCompiler
open RectRegisters (W Item)
open RectShift (front front_ket)
open InteractionLayerNext (PortAction chain chain_action Printed chain_printed)
open InteractionLayerNext.Rows (directed)
open RowRecursionPrice (tolerance)
variable {n d v N L : ℕ} {S R : Box} {ε δ A : ℝ}
structure Pieces where
  init : Box
  middle : Box
  swap : Box

def bundle (n d : ℕ) (p : Pieces) (S : Box) :=
  chain (chain (chain p.init (unpack n S)) p.middle) (finish n d S p.swap)

def program (hn : 2≤n) (hd : 2≤d) (N : ℕ) (p : Pieces) :=
  bundle n d p (ready hn hd N)

theorem three (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N) (p : Pieces)
    (a : PortAction p.init.2 (fun i : Item (d*v) d v => ket i.input) start 0)
    (b : PortAction p.middle.2 (upper (n:=d*v) (v:=v) hd) (lower hd) (tolerance A L/8))
    (c : Transfer p.swap (d*v) d v hd) :
    Enc (program hn hd N p) (d*v) d v (by omega) (tolerance A L) := by
  let S := ready hn hd N
  have e : 0 < tolerance A L := Real.exp_pos _
  have he : 0 ≤ 1/(denominator N:ℝ) + tolerance A L/8 := by positivity
  have g := ready_port hn hd h v
  have t := chain_action (c:=p.init) (c':=unpack (d*v) S) a (unpack_run (S:=S) hd he g)
  have u := chain_action (c:=chain p.init (unpack (d*v) S)) (c':=p.middle) t b
  have w := chain_action (c:=chain (chain p.init (unpack (d*v) S)) p.middle)
    (c':=finish (d*v) d S p.swap) u (finish_run (S:=S) hd he g c)
  obtain ⟨i,j,r⟩ := final (S:=program hn hd N p) hd hv w
  refine ⟨i,j,?_⟩
  intro I inst f x
  exact ⟨(r I f x).1,(r I f x).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [defect h]) (norm_nonneg _))⟩

def fixed (p : Pieces) := p.init.2.length + p.middle.2.length + p.swap.2.length

theorem exact_bill (n d : ℕ) (p : Pieces) (S : Box) :
    (bundle n d p S).2.length = fixed p + 3*S.2.length := by
  simp only [bundle,unpack,finish,withWord,InteractionLayerNext.chain_length,leave_length,
    directed,if_true,Model.dagger,List.length_map,List.length_reverse,fixed]
  omega

theorem total (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n) (p : Pieces) :
    (program hn hd N p).2.length ≤ fixed p +
      3*(163000000*(4*6^4*n*(N+1)^5) + (Binary.callAt N n).2.length) := by
  rw [program,exact_bill]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 (cost hn hd h hs)) _

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end
