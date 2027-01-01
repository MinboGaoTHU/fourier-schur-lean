import Reference.Recursion.RowCost

-- Recursive Compiler Row Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary addresses for all spectator blocks and the padded Fourier call. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model InteractionLayerNext EffectiveLibraryBits SmallUniform
open RowRecursionPrint (bits_fast digit_fast)
open BitCircuit (width_function width_product)
open RectRegisters (A)
open SchurVariable (u t)
variable {M N D V : ℕ → ℕ} {F S C : ℕ → Box}

theorem path_width (n : Fast N) (d : Fast D) : Fast (fun i => t (N i) (D i)) := by sorry

theorem label_width (n : Fast N) (d : Fast D) (v : Fast V) :
    Fast (fun i => tag (N i) (D i) (V i)) := by sorry

theorem word_width (n : Fast N) (d : Fast D) :
    Fast (fun i => A (N i) (D i)) := by sorry

theorem invoke (n : Fast N) (d : Fast D) (hc : Printed C) (hf : Printed F) :
    Printed (fun i => fj (N i) (D i) (C i) (F i)) := by sorry

theorem reverse (h : Printed S) : Printed (fun i => InteractionLayerNext.Rows.directed (S i) true) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end

-- Recursive Compiler Child Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single printer for the complete rectangle schedule. Both column
offsets, both inverse calls and the forward call are computed from the
same precision-independent address functions. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model InteractionLayerNext EffectiveLibraryBits SmallUniform
variable {M N D V : ℕ → ℕ} {F S : ℕ → Box} {P : ℕ → Parts}

structure Generated (P : ℕ → Parts) : Prop where
  prepare : Printed (fun i => (P i).create)
  wire : Printed (fun i => (P i).coset)
  middle : Printed (fun i => (P i).hodge)
  replace : Printed (fun i => (P i).replace)
  output : Printed (fun i => (P i).change)

theorem joined (n : Fast N) (d : Fast D) (v : Fast V) (hp : Generated P) (hs : Printed S) :
    Printed (fun i => Explicit.join (N i) (D i) (V i) (P i) (S i)) := by sorry

theorem assembly (m : Fast M) (d : Fast D) (v : Fast V)
    (hm : ∀ i, 1≤M i) (hn : ∀ i, 1≤D i*V i) (hp : Generated P) (hf : Printed F) :
    Printed (fun i => circuit (hm i) (hn i) (P i) (F i)) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end

-- Recursive Compiler Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An integer precision field computed without evaluating a real
ceiling at run time. The same raw circuit serves all width cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model EffectiveLibraryBits SmallUniform
open InteractionLayerNext (Printed)
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrice (tolerance)

def precision (N n : ℕ) := bits n + 3 + 2*N
def address (N n : ℕ) := Nat.pair n (precision N n)
def callAt (N n : ℕ) : Box := ⟨rawWidth (address N n),rawCapacity (address N n)⟩

theorem callAt_print {N M : ℕ → ℕ} (hN : Fast N) (hm : Fast M) :
    Printed (fun q => callAt (N q) (M q)) := by sorry

theorem accuracy {A : ℝ} {N L : ℕ} (hN : (A+1)*L ≤ N) (n : ℕ) :
    (rawCount (address N n):ℝ)*((2:ℝ)^(address N n).unpair.2)⁻¹ ≤ tolerance A L/8 := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end

-- Recursive Compiler Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Circuit hardware for the rectangular Fourier call. Read the precision
and capacity directly from the fixed packed row address. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model EffectiveLibraryBits SmallUniform
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (width delta tolerance)
open RowExtension.Integrated (fields fields_fast)
open RectRegisters (W)
variable {A : ℝ} {N n v L : ℕ}

theorem action (h : (A+1)*L≤N) (n v : ℕ) :
    ∃ hw : W n ≤ (callAt N n).1,
      Restricted.Action (F:=callAt N n) v hw (tolerance A L / 8) := by sorry

def actual (z : ℕ) : Box := callAt z.unpair.1.unpair.1 ((fields z).2.2 * requested z)

theorem requested_fast : Fast requested := by sorry

theorem printed : Printed actual := by sorry

theorem decode (N L M u s w : ℕ) :
    actual (pack N L M u s w) = callAt N (2*delta L u * width M u w) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end
