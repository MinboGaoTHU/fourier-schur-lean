import Reference.Recursion.CutPrice
import Reference.Hecke.BasisChange

-- Recursive Compiler Latch Invert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      slot (flat n 1) (fun _ => !b) x := by sorry

theorem swap (x y : Space n) : run (invert n) (branches x y) = branches y x := by sorry

theorem invert_print (hf : Fast f) :
    Uniform parameters (fun j => f j+1) (fun j => invert (f j)) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Twin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (arm F) (branches x z) = branches x (run (Echo.twin (grow F)) z) := by sorry

def guardList (F : Circuit n) : Circuit (Switch.width n) :=
  invert ((n+1)+(n+1)) ++ arm F ++ invert ((n+1)+(n+1))

theorem guard_run (F : Circuit n) (x z : Space ((n+1)+(n+1))) :
    run (guardList F) (branches x z) = branches (run (Echo.twin (grow F)) x) z := by sorry

theorem halted (F : Circuit n) (z : Space ((n+1)+(n+1))) :
    run (guardList F) (branches 0 z) = branches 0 z ∧
      run (dagger (guardList F)) (branches 0 z) = branches 0 z := by sorry

theorem length (F : Circuit n) : (guardList F).length = 2*F.length + 14*(n+1)+2 := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Close
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cap (n : ℕ) : n ≤ Switch.width n := by sorry

theorem double_pad (x : Space n) :
    branches (double x) 0 = ReachPad (cap n) x := by sorry

theorem clean_run (hv : Rest F δ) {x y : Space n} (hx : ‖run F x - y‖ ≤ ε) :
    ‖run (guardList F) (ReachPad (cap n) x) - ReachPad (cap n) y‖ ≤ ‖x‖*δ + ε := by sorry

def echo (c : Cell) : Cell := ⟨_,guardList c.2⟩
theorem echo_print {C : ℕ → Cell} (hc : Printed C) :
    Printed (fun q => echo (C q)) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Printed (fun q => compare (he q) (l q)) := by sorry

theorem compare_run (e : fits M d K) (hm : 1≤M) (hd : 2≤d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    Maps (compare e (d*v)) (full hd t t v ψ) (full hd t t v ψ) 0 := by sorry

theorem compare_amount (e : fits M d K) (N : ℕ) :
    amount (compare e N) ≤ 12*RowRecursionPrint.count (RowRecursionPrint.bits M)+3+6*(K+3) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem room (e : fits M d K) : fits M d (K+K) := by sorry

def latch (c : Cell) (e : fits M d c.1) (v : ℕ) : Cell :=
  chain (compare (room e) (d*v)) (echo c)

theorem latch_print {C : ℕ → Cell} (hm : Fast f) (hd : Fast g) (hv : Fast u)
    (hc : Printed C) (he : ∀ q, fits (f q) (g q) (C q).1) :
    Printed (fun q => latch (C q) (he q) (u q)) := by sorry

theorem echo_run {c : Cell} {x : Space n} {y : Space m}
    (hv : Rest c.2 δ) (h : Maps c x y ε) :
    Maps (echo c) x y (‖x‖*δ+ε) := by sorry

theorem latch_run {c : Cell} (e : fits M d c.1) (hm : 1≤M) (hd : 2≤d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) {y : Space m} (hv : Rest c.2 δ)
    (h : Maps c (full hd t t v ψ) y ε) :
    Maps (latch c e v) (full hd t t v ψ) y (‖full hd t t v ψ‖*δ+ε) := by sorry

theorem latch_cost (c : Cell) (e : fits M d c.1) (v : ℕ) :
    amount (latch c e v) ≤
      7*amount c + 12*RowRecursionPrint.count (RowRecursionPrint.bits M)+55 := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Echo
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (ha : Maps c x a ε) (hb : Maps c x b δ) : ‖a-b‖ ≤ ε+δ := by sorry

theorem rest_of_image {c : Cell} {x : Space n}
    (h : ‖ket (zeros n) - x‖ ≤ δ) (hc : Maps c x (ket (zeros m)) ε) :
    Rest c.2 (δ+ε) := by sorry

theorem vacuum {c : Cell} (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w))
    (hs : Maps (separator hm hn) (entry hd t ψ)
      (ket (zeros (Resize.size (Stage.header M) M d))) 0)
    (hp : Maps (separator hm hn) (entry hd t ψ) (full hd t t v ψ) δ)
    (hc : Maps c (full hd t t v ψ) (ket (zeros m)) ε) :
    Rest c.2 (δ+ε) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
