import FourierSchur.Recursion.BranchOut

-- Recursive Compiler Branch Split
section

/-! Remove the total generator's default dimensions on promised row instances. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

theorem fork_eq (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M u w)
    (T : Machine) (z : ℕ) (E F : Cell) :
    fork T M u w z E F = branch hm hn u E (lower T z F) := by
  have g (i j : ℕ) (a : 1 ≤ i) (b : 1 ≤ j) (e : i=M) (f : j=RowRecursionChild.cap M u w) :
      branch a b u E (lower T z F) = branch hm hn u E (lower T z F) := by
    subst i j
    rfl
  exact g _ _ (Direct.guard_pos _) (Direct.guard_pos _) (max_eq_right hm) (max_eq_right hn)

theorem fork_run (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M u w)
    (hd : 2≤d) (hs : s≤2*M) (hg : 0≤δ)
    (eu : r+d=u) (es : r+(d+h)=s)
    (he : Enc E (RowRecursionChild.cap M u w) u w (by omega) δ)
    {z : ℕ} (hf : Valid r d h w M hd (lower T z F) ε) :
    Enc (fork T M u w z E F) M s w (by omega) (δ+ε) := by
  subst u s
  rw [fork_eq hm hn]
  exact encode hm hn hd hs hg he hf

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Rule
section

/-! The two actual row recursions feed one ordered encoder on the entire parent register. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}

theorem up_pos (x : Input L M u s w) : 1≤RowRecursionChild.cap M u w := by
  obtain ⟨a,b,c,g⟩ := RowRecursionPrice.scale x
  exact le_min g (Nat.mul_pos (by omega) c)

theorem node (ht : Printed T) (ho : MainPhysical.Ordered V T t K e) (hk : K≤N)
    (x : Input L M u s w) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : InteractionLayerNext.Installed V lib N M (s+w) G R θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork T M u w (pack N L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by
  intro v p hu hp he hf
  obtain ⟨a,b,c,_⟩ := RowRecursionPrice.dimensions x
  have hd : 2≤2*delta L u := by have := (RowRecursionPrice.cut_ok x).2.1;omega
  have hM := (RowRecursionPrice.scale x).2.2.2
  have z := x.upper.trans (Nat.mul_le_mul_left 2 x.site)
  refine fork_run hM (up_pos x) hd z hδ a c he ?_
  apply lower_run ht ho hk x ha hA hm hs hg hi hb hL hη
  have transport (i j : ℕ) (e : i=j) (a : 1 ≤ i) (b : 1 ≤ j)
      (g : Enc F (RowRecursionChild.cap M j v) j v b η) :
      Enc F (RowRecursionChild.cap M i v) i v a η := by
    subst j
    exact g
  exact transport _ _ b _ hp hf

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Rate
section

/-! A single tensor dimension bound works for both children and all four parent calls. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}

theorem height (x : Input L M u s w) (hw : w≤d) (hm : M≤m) (e : ℕ) :
    max 1 ((M:ℝ)/(s+w:ℕ))*((L^2:ℕ):ℝ)^e ≤ Splice.peak L m d e := by
  obtain ⟨_,_,hw',hm'⟩ := RowRecursionPrice.scale x
  have a : (1:ℝ)≤w := by exact_mod_cast hw'
  have b : (1:ℝ)≤Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm'.trans hm)
  have c : (w:ℝ)≤d := by exact_mod_cast hw
  have g : (M:ℝ)≤m := by exact_mod_cast hm
  have q : (M:ℝ)≤(s:ℝ)*w := by exact_mod_cast x.area
  have t : 0<(s:ℝ)+w := by positivity
  have v : Real.sqrt M ≤ (s:ℝ)+w := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨t.le,by nlinarith [sq_nonneg (s:ℝ),sq_nonneg (w:ℝ)]⟩
  have k : (M:ℝ)/((s:ℝ)+w) ≤ Real.sqrt M := by
    apply (div_le_iff₀ t).mpr
    calc
      (M:ℝ) = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left v (Real.sqrt_nonneg _)
  have l : (M:ℝ)/((s:ℝ)+w) ≤ w := (div_le_iff₀ t).mpr (by nlinarith [sq_nonneg (w:ℝ)])
  have z := max_le (le_min (a.trans c) b) (le_min (l.trans c) (k.trans (Real.sqrt_le_sqrt g)))
  unfold Splice.peak
  rw [Nat.cast_add,Nat.cast_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (z.trans (by linarith [le_min (a.trans c) b])) (by positivity)

theorem raise_four {z : ℕ} {P Q : ℝ} (h : P≤Q) (a : Ledger.four T lib J P z) :
    Ledger.four T lib J Q z := by
  have g (c : Cell) (t : Ledger.line lib J P c) : Ledger.line lib J Q c :=
    ⟨t.1,Splice.raise_peak t.2 h⟩
  exact ⟨g _ a.1,g _ a.2.1,g _ a.2.2.1,g _ a.2.2.2⟩

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Bill
section

/-! Two recursive bills and three physical Fourier invocations, with no dependence on the routed circuit lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}

def ordinaryCost (M N b : ℕ) :=
  402000*allowance M + 3*AppendRoute.fee M + 4*b + Lane.coefficient*M*(N+2)^5

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.four T lib b₀ H (pack N L M u s w))
    (he : Paid lib E.2 J X₀ H) (hf : Paid lib F.2 j Y H)
    (hg : Paid lib (Binary.actual (pack N L M u s w)).2 l Z H) :
    let z := pack N L M u s w
    Strict.UniformStop.bothWays lib (fork T M u w z E F)
      (J+j+ordinaryCost M N b₀+3*l) (X₀+Y+4*b₀+3*Z) H := by
  intro z
  have p := (RowRecursionPrice.scale x).2.2.2
  have n := up_pos x
  have hu : u≤2*M := x.site.trans (by omega)
  have a := prepare_charge (E:=E) p n hu (min_le_left _ _) he
  have b := Ledger.linear x q (fun _ => F) Lane.dispatch hf (Strict.UniformStop.at_address x hm hg)
  rw [fork_eq p n]
  have g := serial (x:=prepare p n u E) (y:=lower T z F) a b
  exact Permutation.price g (by unfold ordinaryCost;omega) (by omega)

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Fee
section

/-! Bound the non-Fourier cost by a fixed monomial, independently of the recursion depth. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}

def base := 45402004+Lane.coefficient*3^5

theorem digits (hL : 100≤L) (h : M≤4^L) : RowRecursionPrint.bits M + 1 ≤ L^2 := by
  have g : M+1≤2^(2*L+1) := by
    rw [pow_succ,pow_mul]
    change M+1≤4^L*2
    have : 0<4^L := by positivity
    omega
  have z : RowRecursionPrint.bits M ≤ 2*L+1 := Nat.clog_le_of_le_pow g
  nlinarith

theorem ordinary_bound (hL : 100≤L) (h : M≤4^L) (e : ℕ) :
    ordinaryCost M (L^2) (M*(L^2)^e) ≤ base * (M*L^(2*(e+8))) := by
  have hn : 1≤L^2 := Nat.pow_pos (by omega)
  have a : allowance M ≤ Permutation.scale M (L^2) e := Ledger.block hn (digits hL h) (by omega)
  have b : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  have c := Permutation.rectangle_scale hn M e
  have d := Permutation.power (M:=M) (a:=e) (e:=e) hn (by omega)
  rw [pow_mul]
  change _ ≤ base * Permutation.scale M (L^2) e
  unfold ordinaryCost base
  rw [Nat.add_mul 45402004]
  omega

end FourierSchur.RecursiveCompiler.Branch

end
end
