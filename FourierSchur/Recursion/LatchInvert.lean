import FourierSchur.Recursion.CutPrice
import FourierSchur.Hecke.BasisChange

-- Recursive Compiler Latch Invert
section

/-! A single printed NOT reverses the two full flag sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

def invert (n : ℕ) : Circuit (n+1) := [bitNot (right n 1 0)]

theorem invert_slot (b : Bool) (x : Space n) :
    run (invert n) (slot (flat n 1) (fun _ => b) x) =
      slot (flat n 1) (fun _ => !b) x := by
  rw [← NandCompiler.expand x,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul,map_smul,map_smul,slot_ket,slot_ket]
  have h : Toffoli.flipAt (right n 1 0) (join i (fun _ : Fin 1 => b)) =
      join i (fun _ : Fin 1 => !b) := by
    apply bits_ext
    · intro j
      rw [Toffoli.flipAt,Function.update_of_ne (NandCompiler.separate n 1 j 0),join_left,join_left]
    · intro j
      rw [Subsingleton.elim j 0,Toffoli.flipAt,Function.update_self,join_right,join_right]
  exact congrArg (fun s : Space (n+1) => x i • s) ((not_run _ _).trans (congrArg ket h))

theorem swap (x y : Space n) : run (invert n) (branches x y) = branches y x := by
  rw [branches,map_add,invert_slot,invert_slot]
  exact add_comm _ _

theorem invert_print (hf : Fast f) :
    Uniform parameters (fun j => f j+1) (fun j => invert (f j)) :=
  uniform_not (i:=fun j => right (f j) 1 0) (nplus hf (fast_const 1)) (by
    change Fast (fun j => f j+0)
    exact nplus hf (fast_const 0))

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Twin
section

/-! Exact identity on the entire stopped sector, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open DigitalPulse.Edge
open PulseSlot.Variable.Physical.Digit.Unified

theorem on_branches (F : Circuit n) (x z : Space ((n+1)+(n+1))) :
    run (arm F) (branches x z) = branches x (run (Echo.twin (grow F)) z) := by
  apply (split (flat ((n+1)+(n+1)) 1)).injective
  apply PiLp.ext
  intro b
  have h : b = (fun _ => b 0) := funext fun i => congrArg b (Subsingleton.elim i 0)
  have ne : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun e => Bool.false_ne_true (congrFun e 0)
  by_cases hb : b 0 = false
  · have e := Switch.off F (branches x z) b hb
    unfold Switch.branch at e
    rw [e,h,hb]
    simp [branches,slot_block,ne]
  · have e := Switch.on F (branches x z)
    unfold Switch.branch at e
    rw [h,Bool.eq_true_of_not_eq_false hb,e]
    simp [branches,slot_block,Ne.symm ne]

def guardList (F : Circuit n) : Circuit (Switch.width n) :=
  invert ((n+1)+(n+1)) ++ arm F ++ invert ((n+1)+(n+1))

theorem guard_run (F : Circuit n) (x z : Space ((n+1)+(n+1))) :
    run (guardList F) (branches x z) = branches (run (Echo.twin (grow F)) x) z := by
  rw [guardList,run_append,run_append,swap,on_branches,swap]

theorem halted (F : Circuit n) (z : Space ((n+1)+(n+1))) :
    run (guardList F) (branches 0 z) = branches 0 z ∧
      run (dagger (guardList F)) (branches 0 z) = branches 0 z := by
  have h := guard_run F 0 z
  rw [map_zero] at h
  refine ⟨h,?_⟩
  rw [run_dagger]
  exact (run (guardList F)).symm_apply_eq.mpr h.symm

theorem length (F : Circuit n) : (guardList F).length = 2*F.length + 14*(n+1)+2 := by
  rw [guardList,List.length_append,List.length_append,Switch.arm_length]
  simp only [invert,List.length_singleton]
  omega

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Close
section

/-! The active sector on a clean spare and the common forward and reverse printers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open PulseSlot.Variable.Physical.Digit.Unified

theorem cap (n : ℕ) : n ≤ Switch.width n := by unfold Switch.width;omega

theorem double_pad (x : Space n) :
    branches (double x) 0 = ReachPad (cap n) x := by
  rw [RowRecursion.empty_last,double,← ReachPad_add,← ReachPad_add,ReachPad_comp,ReachPad_comp]

theorem clean_run (hv : Rest F δ) {x y : Space n} (hx : ‖run F x - y‖ ≤ ε) :
    ‖run (guardList F) (ReachPad (cap n) x) - ReachPad (cap n) y‖ ≤ ‖x‖*δ + ε := by
  rw [← double_pad,← double_pad,guard_run,RowRecursionBoundary.branch_error]
  exact Switch.twin_error hv hx

def echo (c : Cell) : Cell := ⟨_,guardList c.2⟩
theorem echo_print {C : ℕ → Cell} (hc : Printed C) :
    Printed (fun q => echo (C q)) := by
  have a := nplus hc.1 (fast_const 1)
  have b := nplus a a
  have h := invert_print b
  have p := TMAdjoint.uniform_append (TMAdjoint.uniform_append h
    (Switch.arm_uniform hc.1 hc.2.1)) h
  exact ⟨nplus b (fast_const 1),p,TMAdjoint.uniform_dagger p⟩

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Flag
section

/-! A physical comparison of both length headers and its binary gate printer. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

def compare (e : fits M d K) (N : ℕ) : Cell := ⟨K+3,trigger e N⟩

theorem compare_print (hm : Fast f) (hd : Fast g) (hk : Fast u) (hn : Fast l)
    (he : ∀ q, fits (f q) (g q) (u q)) :
    Printed (fun q => compare (he q) (l q)) := by
  have a := Stage.header_fast hm
  have b := Stage.body_fast hm hd
  have c := nplus hk (fast_const 3)
  have p := TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform (Guard.test_print hm a b hn) c
      (fun q => (he q).trans (Nat.le_add_right _ 3)))
    (RowRecursionPrint.route_print (Guard.size_fast hm a b) hk (fun q => Guard.strict (he q))))
    (RowRecursionPrint.finish_print hk)
  exact ⟨c,p,TMAdjoint.uniform_dagger p⟩

theorem compare_run (e : fits M d K) (hm : 1≤M) (hd : 2≤d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    Maps (compare e (d*v)) (full hd t t v ψ) (full hd t t v ψ) 0 := by
  refine ⟨address e,address e,?_⟩
  change ‖run (trigger e (d*v)) _ - _‖ ≤ _
  exact le_of_eq ((congrArg norm (sub_eq_zero.mpr (active e hm hd t v ψ))).trans (norm_zero))

theorem compare_amount (e : fits M d K) (N : ℕ) :
    amount (compare e N) ≤ 12*RowRecursionPrint.count (RowRecursionPrint.bits M)+3+6*(K+3) :=
  Nat.add_le_add_right (trigger_price e N) _

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Print
section

/-! One controlled suffix with a spare sector and one overflow bit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open PulseSlot.Variable.Physical.Digit.Unified
theorem room (e : fits M d K) : fits M d (K+K) := e.trans (Nat.le_add_right _ _)

def latch (c : Cell) (e : fits M d c.1) (v : ℕ) : Cell :=
  chain (compare (room e) (d*v)) (echo c)

theorem latch_print {C : ℕ → Cell} (hm : Fast f) (hd : Fast g) (hv : Fast u)
    (hc : Printed C) (he : ∀ q, fits (f q) (g q) (C q).1) :
    Printed (fun q => latch (C q) (he q) (u q)) :=
  chain_printed (compare_print hm hd (nplus hc.1 hc.1) (nprod hd hv) (fun q => room (he q)))
    (echo_print hc)

theorem echo_run {c : Cell} {x : Space n} {y : Space m}
    (hv : Rest c.2 δ) (h : Maps c x y ε) :
    Maps (echo c) x y (‖x‖*δ+ε) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.trans (cap _),b.trans (cap _),?_⟩
  have t := clean_run hv h
  rw [ReachPad_comp,ReachPad_comp,LinearIsometry.norm_map] at t
  exact t

theorem latch_run {c : Cell} (e : fits M d c.1) (hm : 1≤M) (hd : 2≤d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) {y : Space m} (hv : Rest c.2 δ)
    (h : Maps c (full hd t t v ψ) y ε) :
    Maps (latch c e v) (full hd t t v ψ) y (‖full hd t t v ψ‖*δ+ε) := by
  have g := (compare_run (room e) hm hd t v ψ).seq (echo_run hv h)
  rw [zero_add] at g
  exact g

theorem latch_cost (c : Cell) (e : fits M d c.1) (v : ℕ) :
    amount (latch c e v) ≤
      7*amount c + 12*RowRecursionPrint.count (RowRecursionPrint.bits M)+55 := by
  have s := compare_amount (room e) (d*v)
  apply (amount_chain _ _).trans
  have eq : amount (echo c) = 2*c.2.length + 14*(c.1+1)+2 + 6*Switch.width c.1 := by
    unfold amount echo
    exact congrArg (· + 6*Switch.width c.1) (length _)
  rw [eq]
  unfold Switch.width
  change _ ≤ 7*(c.2.length+6*c.1)+_+_
  omega

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Echo
section

/-! Recover the spare error from the separated vacuum input, with no spectral assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open DigitalPulse.Edge.Echo (pad_zero)

theorem compare_images {c : Cell} {x : Space n} {a b : Space m}
    (ha : Maps c x a ε) (hb : Maps c x b δ) : ‖a-b‖ ≤ ε+δ := by
  obtain ⟨u,v,ha⟩ := ha
  obtain ⟨_,_,hb⟩ := hb
  rw [← (ReachPad v).norm_map (a-b),map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (run c.2 (ReachPad u x)) _).trans
    (add_le_add (by rw [norm_sub_rev];exact ha) hb)

theorem rest_of_image {c : Cell} {x : Space n}
    (h : ‖ket (zeros n) - x‖ ≤ δ) (hc : Maps c x (ket (zeros m)) ε) :
    Rest c.2 (δ+ε) := by
  obtain ⟨a,b,hc⟩ := hc
  unfold Rest
  rw [pad_zero] at hc
  apply (norm_sub_le_norm_sub_add_norm_sub _ (run c.2 (ReachPad a x)) _).trans
  refine add_le_add ?_ hc
  rw [← map_sub,LinearIsometryEquiv.norm_map,← pad_zero a,← map_sub,LinearIsometry.norm_map]
  exact h

theorem vacuum {c : Cell} (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w))
    (hs : Maps (separator hm hn) (entry hd t ψ)
      (ket (zeros (Resize.size (Stage.header M) M d))) 0)
    (hp : Maps (separator hm hn) (entry hd t ψ) (full hd t t v ψ) δ)
    (hc : Maps c (full hd t t v ψ) (ket (zeros m)) ε) :
    Rest c.2 (δ+ε) := by
  have a := compare_images hs hp
  rw [zero_add] at a
  exact rest_of_image a hc

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
