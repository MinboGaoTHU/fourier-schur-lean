import FourierSchur.Recursion.BranchSplit

-- Recursive Compiler Branch Tape
section

/-! One device, library table and precision are shared by all the sites of the traversal. -/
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
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

structure Setup (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e L m d : ℕ) (α : ℝ) : Prop where
  printed : Printed T
  ordered : Ordered V T t K e
  loaded : access V table t K
  large : 100≤L
  positive : 1≤d
  narrow : d≤m
  finite : m≤4^L
  bounded : (m:ℝ)≤Real.exp L
  accuracy : 0<α
  clock : Permutation.start K ⌈α⌉₊ 2 ≤ L

variable (env : Setup V T table t K e L m d α)
include env

theorem area (hu : u≤m) (hw : w≤m) : ((u*w:ℕ):ℝ) ≤ Real.exp (2*L) := by
  rw [two_mul,Real.exp_add,Nat.cast_mul]
  exact mul_le_mul ((Nat.cast_le.mpr hu).trans env.bounded) ((Nat.cast_le.mpr hw).trans env.bounded)
    (by positivity) (Real.exp_pos _).le

theorem clocks : K≤L^2 ∧ (α+1)*L ≤ ((L^2:ℕ):ℝ) ∧
    840+5*2+(α+1)≤(L:ℝ) ∧ (m:ℝ)≤Real.exp (L^2:ℕ) := by
  obtain ⟨k,_,g⟩ := Permutation.stages env.clock
  have b : α≤(⌈α⌉₊:ℝ) := Nat.le_ceil _
  have c : α+1≤(L:ℝ) := by linarith
  refine ⟨k,?_,by linarith,env.bounded.trans (Real.exp_le_exp.mpr ?_)⟩
  · rw [Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  · exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) L

theorem dimension (x : Input L M u s w) (h : M≤m) :
    ((s+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ) := by
  have a : (s:ℝ)+w ≤ 5*(m:ℝ) := by
    exact_mod_cast (show s+w≤5*m by have := x.site;have := x.upper;have := x.narrow;omega)
  have l : 100≤(L:ℝ) := by exact_mod_cast env.large
  have b : 5≤Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  rw [Nat.cast_add,Nat.cast_pow]
  refine a.trans ((mul_le_mul b env.bounded (by positivity) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Main
section

/-! At an internal site install exactly the four ordered calls from the common library. -/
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
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}
variable (env : Setup V T table t K e L m d α)
include env

theorem bank (x : Input L M u s w) (h : M≤m) :
    ∃ G R θ, G ≤ (L^2)^t ∧ InteractionLayerNext.Installed V (joinBank table (L^2))
      (L^2) M (s+w) G R θ := by
  have hn := (clocks env).1
  have g := (Nat.cast_le.mpr h).trans (clocks env).2.2.2
  have y := dimension env x h
  have p := (RowRecursionPrice.scale x).2.2.2
  have b : 1≤s+w := by have := x.extend;omega
  obtain ⟨f,r,ε,hf,_,hi⟩ := env.loaded _ hn M (s+w) p b g y
  exact ⟨f,MainPhysical.overhead t (L^2),ε,hf,MainPhysical.joined hi
    (fun _ _ _ hf => ⟨M,s+w,p,b,g,y,hf⟩) (MainPhysical.union_price env.loaded hn)⟩

theorem ledger (x : Input L M u s w) (h : M≤m) (hw : w≤d) :
    Ledger.four T (joinBank table (L^2)) (M*(L^2)^e) (peak L m d e)
      (pack (L^2) L M u s w) := by
  obtain ⟨a,b,_,c⟩ := clocks env
  obtain ⟨G,R,θ,g,v⟩ := bank env x h
  exact raise_four (height x hw h e) (Ledger.issue env.printed env.ordered a x env.accuracy b
    ((Nat.cast_le.mpr h).trans c) (dimension env x h) g v)

theorem internal (x : Input L M u s w) (h : M≤m) (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork T M u w (pack (L^2) L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by
  obtain ⟨a,b,r,c⟩ := clocks env
  obtain ⟨G,R,θ,g,v⟩ := bank env x h
  have y : (M:ℝ)≤Real.exp (2*L) := (Nat.cast_le.mpr h).trans
    (env.bounded.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])))
  exact node env.printed env.ordered a x env.accuracy b ((Nat.cast_le.mpr h).trans c)
    (dimension env x h) g v y r hδ hη

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Cost
section

/-! Separate the exact three direct Fourier lengths from the parent gate count. -/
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
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

def calls (L M u w : ℕ) :=
  3*(Binary.callAt (L^2) (2*delta L u * width M u w)).2.length

def unitCost (e L : ℕ) := L^(2*(e+8))

variable (env : Setup V T table t K e L m d α)
include env

theorem payment (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork T M u w z E F)
      (J+j+base*(M*unitCost e L)+calls L M u w)
      (X₀+Y+4*(M*unitCost e L)) (peak L m d e) := by
  intro z
  have g := Paid.gates (joinBank table (L^2)) (Binary.actual z).2 (peak L m d e)
  have b := fork_charge (E:=E) (F:=F) x ((Nat.cast_le.mpr h).trans (clocks env).2.2.2)
    (ledger env x h hw) he hf g
  have f := ordinary_bound env.large (h.trans env.finite) e
  have a := Permutation.power (M:=M) (a:=e) (e:=e)
    (show 1≤L^2 from Nat.pow_pos (by have := env.large;omega)) (by omega)
  unfold Permutation.scale at a
  rw [← pow_mul L 2 (e+8)] at a
  unfold z at g b
  rw [Binary.decode] at b
  apply Permutation.price b.1
  · unfold calls unitCost
    omega
  · unfold unitCost
    omega

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Fit
section

/-! The capacity clipped by the parent rectangle agrees with the global capacity in both children. -/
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
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

theorem clip (h : u≤s) (g : v≤w) (m : ℕ) :
    RowRecursionChild.cap (min m (s*w)) u v = min m (u*v) := by
  unfold RowRecursionChild.cap
  rw [min_assoc,min_eq_right (Nat.mul_le_mul h g)]

theorem sign_bound (hm : 1≤M) (hL : 100≤L) (h : M≤4^L) (e : ℕ) :
    SignPost.cost M+SignSort.preCost M ≤ 400000000*(M*unitCost e L) := by
  have b := SignPost.cost_le M
  have a : SignSort.preCost M ≤ 200000000*allowance M := by
    unfold SignSort.preCost RowRecursionPrint.Stage.allowance RowRecursionPrint.bits
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hn : 1≤L^2 := Nat.pow_pos (by omega)
  have g : allowance M ≤ M*(L^2)^(e+8) := Ledger.block hn (digits hL h) (by omega)
  rw [← pow_mul] at g
  have f := a.trans (Nat.mul_le_mul_left 200000000 g)
  change SignPost.cost M ≤ SignSort.preCost M at b
  unfold unitCost
  omega

theorem local_error (α : ℝ) (L : ℕ) : tolerance α L ≤ gap α L := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Cells
section

/-! The exact Fourier length bill follows the request list, including reversed transposition sites. -/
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
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}
open RecursionNode (Site sites load convertPair)
open RowRecursionChild (cap)
open Encoding (up Plan)
open Permutation (lengths total)

def debit (L m : ℕ) (xs : List Site) :=
  ((xs.flatMap (Site.requests L m)).map (lengths L)).sum

theorem debit_append (L m : ℕ) (xs ys : List Site) :
    debit L m (xs++ys) = debit L m xs + debit L m ys := by
  simp [debit]

theorem debit_row (L m u s w : ℕ) :
    debit L m [.extend u s w] = calls L (min m (s*w)) u w := by
  simp [debit,Site.requests,RowRecursionPrice.fourier,RowRecursionPrice.boundary,
    calls,lengths,List.replicate_succ]
  omega

theorem debit_perm (L m u w : ℕ) (b : Bool) :
    debit L m [.perm u w b] = total L (min m (u*w)) u w := by
  cases b <;> simp [debit,Site.requests,total]

theorem debit_turn (h : r<w) (L m : ℕ) :
    debit L m (convertPair r w) =
      total L (min m (r*w)) w r + total L (min m (r*w)) r w := by
  have e : convertPair r w = [.perm w r true] ++ [.perm r w false] := by
    simp only [convertPair,if_pos h,List.cons_append,List.nil_append]
  simp only [e,debit_append,debit_perm,Nat.mul_comm w r]

end FourierSchur.RecursiveCompiler.Branch

end
end
