import FourierSchur.ExteriorPowers.ExteriorFlowDockCode
import FourierSchur.RowOperations.RowCircuitGeneratorInput

-- Recursive Compiler Market By Cap Rotor
section

/-! The permutation uses exactly the same tickets and changes of basis at this capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

theorem equipped (h : InstalledAt V table t L M)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    PermutationCalls.regular V (joinBank table (L^2)) t L M r v A := by
  have hr := (RowHalvingScale.data x).2.2.1
  intro a y
  obtain ⟨_,hm,_,hD,ha',_,_,_,_,he,_⟩ := (PermutationNetwork.accuracy x ha hB hb).1 a y
  exact h a.D hm (by omega) ha' he

theorem device_maps (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ)
    (hf : complete X (tolerance A L/8)) :
    let u := device X T (job L M r v A i)
    ∀ y : InitLaunch.Domain M r v,
      let a := InitWires.src y.val
      let b := permuted (RowHalvingScale.data x).2.2.1 y
      let err := Real.exp (-(A:ℝ)*L)
      Maps u a b err ∧ Maps (Insertion.undo u) b a err := by
  intro u y
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have q := PermutationCalls.action ht ho hn x ha hB hb (equipped h x ha hB hb)
    hp hL he he le_rfl (by rw [two_mul]) i PermutationPreparation.machine (block X 3) (block X 2)
    (PermutationPreparation.prepared x A i) (children x hB hb i hf) y
  exact ⟨q,q.reverse⟩

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

theorem tariff (X : Family) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device X T (job L M r v A i)
    let b := constant * scale M (L^2) e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (b + total X L M r v) (scale M (L^2) e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by
  intro u b
  have p := equipped h x ha hB hb
  obtain ⟨g,hg,q⟩ := net X ht ho hn x ha hB hb p hp i
  have f := (Permutation.coverage ho hn x ha hB hb p).expand q
  have eq : ((PermutationCalls.codes L M r v A).map (fun _ => M*(L^2)^e)).sum =
      Permutation.area L M r A e := by
    rw [List.map_const',List.sum_replicate,Permutation.label_count,smul_eq_mul]
    rfl
  rw [eq] at f
  obtain ⟨a,c⟩ := Permutation.budget x ha hB hb e
  exact Permutation.price (X:=u) f (by unfold b;omega) c

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Symbols
section

/-! Binary construction of serial, shifted and reversed instruction words. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open TMList (Rows)
open RecursionNodePrint (append_fast single_fast)
variable {α : Type} [Data α] {u v : α → Word}
variable {z o i : α → ℕ} {r : α → Bool}

def WritesWord (u : α → Word) :=
  ∀ {o : α → ℕ} {b : α → Bool}, Fast o → Fast b →
    Fast (fun x => Rows.mk (u x (o x) (b x)))

theorem literal (hi : Fast i) (hz : Fast z) :
    WritesWord (fun x => atom (i x) (z x)) :=
  fun ho hb => single_fast (hb.pair (ho.pair (hi.pair hz)))

theorem WritesWord.chain (h : WritesWord u) (g : WritesWord v) :
    WritesWord (fun x => concatenate (u x) (v x)) := by
  intro o b ho hb
  have p := h ho hb
  have q := g ho hb
  have f := hb.branch (append_fast q p) (append_fast p q)
  convert f using 1
  funext x
  simp only [concatenate]
  cases b x <;> rfl

theorem WritesWord.leave (h : WritesWord u) (hz : Fast z) :
    WritesWord (fun x => shift (z x) (u x)) :=
  fun ho hb => h (nplus ho hz) hb

theorem WritesWord.adjoint (h : WritesWord u) :
    WritesWord (fun x => invert (u x)) := fun ho hb => h ho hb.not

theorem WritesWord.by_flag (hr : Fast r) (h : WritesWord u) (g : WritesWord v) :
    WritesWord (fun x => if r x then u x else v x) := by
  intro o b ho hb
  have f := hr.branch (h ho hb) (g ho hb)
  convert f using 1
  funext x
  simp only
  cases r x <;> rfl

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Length
section

/-! Geometric bound for the emitted word, counting all repeated invocations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RecursionNode (fourierChildren charges Weighted)
variable {P g : ℕ}

theorem length_induction {z S Z : ℝ}
    (h : Device T table K e P g) (ha : 0<α) (hl : enough K L j α)
    (hm : m≤2^j) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L)
    (hp : 0≤z) (hz : 0≤Z)
    (hb : Weighted (joinBank table (L^2)) (charges z Z)) (hS : peak L m d e≤S) :
    (forward T L j α m d).2.length ≤ 2*(P*L^g*(1+⌈S^z*Z⌉₊))*m := by
  induction j generalizing α m d with
  | zero =>
    rw [pow_zero] at hm
    change (Direct.Explicit.Binary.callAt (L^2) m).2.length ≤ _
    rw [Splice.tiny_length (by omega)]
    exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨_,⟨_,hr⟩,hc,_,hs⟩ := unfolded h ha hl hm hd hw he
    let X := forward T L j (α+9)
    let A := P*L^g*(1+⌈S^z*Z⌉₊)
    have total : volume X L m d * 2 ≤ 2*A*m := by
      refine total_bound (X:=X) (s:=2*A) ?_ hs
      intro x hx
      obtain ⟨_,hlt,h1,h2⟩ := hc x hx
      have sm := RecursionNode.member_le x.1 ((fourierChildren L m d).map Prod.fst)
        (List.mem_map.mpr ⟨x,hx,rfl⟩)
      have st : x.1≤2^j := by rw [pow_succ] at hm;omega
      exact ih (by linarith : 0<α+9) (descend hl) st h1 (h2.le.trans (min_le_right ..))
        ((Nat.cast_le.mpr hlt.le).trans he)
        ((width_step hlt.le (le_trans h2.le (min_le_left ..))).trans hS)
    have pay := made hr hp hz hb hS
    change (forward T L (j+1) α m d).2.length ≤
      P*m*L^g*(1+⌈S^z*Z⌉₊)+volume X L m d at pay
    have eq : P*m*L^g*(1+⌈S^z*Z⌉₊) = A*m := by unfold A;ring
    rw [eq] at pay
    change _ ≤ 2*A*m
    rw [mul_assoc] at total ⊢
    omega

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Orient
section

/-! One active bank suffices to turn a tableau or close the inverse Fourier circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InteractionLayerNext (chain_printed)
open InteractionLayerNext.Rows (directed)
open SignedTransposition (exchanged exchanged_fast exchanged_job steps)
open Strict.UniformStop (bothWays dual)
open Splice (peak raise_peak peak_bound steps_paid gap terminal terminal_action)
open Permutation (start)
variable {E : Cell} {U : Machine} {a δ : ℝ} {J k : ℕ}

theorem site_port (ht : Printed T) (ho : Ordered V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (hw : w ≤ d) (i : ℕ) :
    let z := job L M r w ⌈a⌉₊ i
    Permutation.exact_output x (device X T z) a ∧
    Paid (joinBank table (L^2)) (device X T z).2
      (portFee X L M r w e) (M*L^(2*(e+8))) (peak L M d e) := by
  obtain ⟨hn,hb,hr⟩ := Permutation.stages hL
  rw [add_assoc (840+5*B)] at hr
  have hg := tariff X ht ho hn x hx hB hb h (ha.trans_le (Nat.le_ceil a)) i
  unfold Permutation.scale at hg
  rw [Nat.cast_pow,← pow_mul,← pow_mul] at hg
  refine ⟨?_,raise_peak hg.1 (peak_bound x hw e)⟩
  intro y
  have q := device_maps ht ho hn x hx hB hb h (ha.trans_le (Nat.le_ceil a)) hr i hX y
  have le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.le_ceil a))
    (Nat.cast_nonneg (α:=ℝ) L))
  exact ⟨q.1.weaken le,q.2.weaken le⟩

theorem closing (ht : Printed T) (ho : Ordered V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (he : Enc E M M w (by have := (RowHalvingScale.data x).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J k (peak L M w e)) :
    let z := close X T (job L M M w ⌈a⌉₊ i) E
    (∃ hw : RectRegisters.W M ≤ z.1,
      Direct.Explicit.Restricted.Action (F:=directed z true) w hw (δ+gap a L)) ∧
    bothWays (joinBank table (L^2)) z (J+portFee X L M M w e)
      (k+M*L^(2*(e+8))) (peak L M w e) := by
  obtain ⟨f,p⟩ := site_port ht ho h hX ha hB hx hL x le_rfl i
  let u := device X T (job L M M w ⌈a⌉₊ i)
  exact ⟨Splice.terminal_action (p:=E) (u:=u) (RowHalvingScale.data x).2.2.1 he (fun y => (f y).1),
    dual (serial (x:=E) (y:=directed u true) hp p.dagger)⟩

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Decoder
section

/-! One finite dispatch table for ordinary jobs and adjoints under arbitrary wire offsets. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds dispatch lookup key)
open RowHalvingPrint (binaryPair_fast)

def machine (l : List Machine) :=
  let Z := lookup Splice.small l
  dispatch Splice.small [Z,fun i => undo (Z i)]

def slot (s : Token) := key s.2.1 (if s.1 then 1 else 0) (Nat.pair s.2.2.1 s.2.2.2)

theorem machine_print {l : List Machine} (hl : ∀ V ∈ l, Printed V) : Printed (machine l) := by
  have hv := Roll.lookup_print Splice.small_print hl
  apply Roll.dispatch_print Splice.small_print
  intro V hV
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hV
  rcases hV with rfl|rfl
  · exact hv
  · exact Insertion.inverse_print hv

theorem slot_fast : Fast slot := by
  have h := fast_id (α:=Token)
  exact binaryPair_fast h.snd.fst (binaryPair_fast (h.fst.branch (fast_const 1) (fast_const 0))
    (binaryPair_fast h.snd.snd.fst h.snd.snd.snd))

theorem primitive {l : List Machine} (hi : l.getD i Splice.small = U) (q : ℕ)
    {read : Token → List ℕ} (hs : ∀ o b, read (b,o,i,q) = [slot (b,o,i,q)]) :
    Represents (machine l) read (atom i q) (U q) := by
  apply singleton
  intro b o
  rw [hs]
  let Z := Roll.lookup Splice.small l
  have e : Z (Nat.pair i q) = U q := by simp only [Z,Roll.lookup,Nat.unpair_pair,hi]
  rw [← e]
  cases b
  · exact Roll.at_key (l:=[Z,fun n => undo (Z n)]) (U:=Splice.small)
      (T:=Z) (i:=0) rfl o (Nat.pair i q)
  · exact Roll.at_key (l:=[Z,fun n => undo (Z n)]) (U:=Splice.small)
      (T:=fun n => undo (Z n)) (i:=1) rfl o (Nat.pair i q)

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Layout
section

/-! The three placements of a recursive Fourier word inside one rectangular encoder. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Direct.Explicit
open InteractionLayerNext.Order (wordSize)
open RecursiveTransform.Front (ordinary)
variable {read : Token → List ℕ} {a b c d' u : Word}

def applyWord (n d : ℕ) (a u : Word) :=
  concatenate a (shift (SchurVariable.u n) (shift (Lane.keySize n d) u))

def bundleWord (n d : ℕ) (b c d' u : Word) :=
  let w := shift (wordSize n d) u
  concatenate (concatenate (concatenate b (shift (RectRegisters.W n) (invert u))) c)
    (concatenate (concatenate (shift (RectRegisters.W n) w) d') (invert w))

def rectangleWord (n d : ℕ) (a b c d' u : Word) :=
  bundleWord n d b c d' (applyWord n d a u)

theorem represents_cell (hn : 2≤n) (hd : 2≤d) (N v : ℕ)
    (ha : Represents T read a (ordinary hn hd (Lane.denominator N)))
    (hb : Represents T read b (Lane.pieces hn d v N).init)
    (hc : Represents T read c (Lane.pieces hn d v N).middle)
    (hd' : Represents T read d' (Lane.pieces hn d v N).swap)
    (hu : Represents T read u F) :
    Represents T read (rectangleWord n d a b c d' u) (cell hn hd v N F) := by
  have e := ha.chain ((hu.leave (Lane.keySize n d)).leave (SchurVariable.u n))
  have w := e.leave (wordSize n d)
  exact ((hb.chain (e.adjoint.leave (RectRegisters.W n))).chain hc).chain
    (((w.leave (RectRegisters.W n)).chain hd').chain w.adjoint)

variable {a' b' c' d₀ u' : ℕ → Word}

theorem rectangle_write (hn : Fast f) (hd : Fast g)
    (ha : WritesWord a') (hb : WritesWord b') (hc : WritesWord c')
    (hd' : WritesWord d₀) (hu : WritesWord u') :
    WritesWord (fun q => rectangleWord (f q) (g q) (a' q) (b' q) (c' q) (d₀ q) (u' q)) := by
  have hs := RowRecursionPrint.bits_fast hn
  have hw := nplus hs (nprod hn (RowRecursionPrint.digit_fast hd))
  have hk := nprod hn (RowRecursionPrint.digit_fast (nplus hd hn))
  have e : WritesWord (fun q => applyWord (f q) (g q) (a' q) (u' q)) :=
    ha.chain (WritesWord.leave (hu.leave hk) hs)
  have r := recordSize_fast.comp hn
  have w : WritesWord (fun q => shift (wordSize (f q) (g q)) (applyWord (f q) (g q) (a' q) (u' q))) :=
    e.leave hw
  intro z rev hz hr
  exact WritesWord.chain
    (WritesWord.chain (hb.chain (WritesWord.leave e.adjoint r)) hc)
    (WritesWord.chain (WritesWord.chain (w.leave r) hd') w.adjoint) hz hr

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Poly
section

/-! Absorb the integer rounding and physical padding into one power of the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open Recursion (weight radius_nonneg radius_one)
variable {z : ℝ} {P g r : ℕ}

def costPower (e g r : ℕ) (z : ℝ) := g+3+((2*e+1)*⌈z⌉₊+r)

theorem redress (hp : 0≤z) (hd : 1≤d) (hw : d≤m) (hl : 6≤L) :
    (peak L m d e)^z * (L:ℝ)^r ≤
    Recursion.radius m d ^ z * (L:ℝ)^((2*e+1)*⌈z⌉₊+r) := by
  have h6 : (6:ℝ)≤L := by exact_mod_cast hl
  have h1 : (1:ℝ)≤L := by linarith
  have hr := radius_nonneg m d
  have hsq : peak L m d e ≤ Recursion.radius m d * (L:ℝ)^(2*e+1) := by
    rw [pow_succ]
    change 3*Recursion.radius m d * (L:ℝ)^(2*e) ≤ _
    linarith only [mul_le_mul_of_nonneg_right (show (3:ℝ)≤L by linarith)
      (mul_nonneg hr (pow_nonneg (Nat.cast_nonneg (α:=ℝ) L) (2*e)))]
  rw [pow_add _ _ r,← mul_assoc,pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h0 : 0 ≤ peak L m d e := mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)
  refine (Real.rpow_le_rpow h0 hsq hp).trans ?_
  rw [Real.mul_rpow hr (by positivity),← Real.rpow_natCast ((L:ℝ)^(2*e+1)) ⌈z⌉₊]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h1)
    (Nat.le_ceil z)) (Real.rpow_nonneg hr _)

theorem cost_pay (hp : 0≤z) (hd : 1≤d) (hw : d≤m) (hl : 6≤L) (hP : P≤L) :
    ((2*(P*L^g*(1+⌈(peak L m d e)^z*(L:ℝ)^r⌉₊))*m:ℕ):ℝ) ≤
      weight z m d * (L:ℝ)^(costPower e g r z) := by
  let R := Recursion.radius m d ^ z * (L:ℝ)^((2*e+1)*⌈z⌉₊+r)
  have h6 : (6:ℝ)≤L := by exact_mod_cast hl
  have h1 : (1:ℝ)≤L := by linarith
  have hR : 1≤R := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (radius_one (hd.trans hw) hd) hp) (one_le_pow₀ h1)
  have h0 : 0 ≤ peak L m d e :=
    mul_nonneg (mul_nonneg (by norm_num) (radius_nonneg _ _)) (by positivity)
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ (peak L m d e)^z*(L:ℝ)^r by positivity)
  have hl' : 2 * (1+((⌈(peak L m d e)^z*(L:ℝ)^r⌉₊:ℕ):ℝ)) ≤ L*R := by
    have hs : (peak L m d e)^z * (L:ℝ)^r ≤ R := redress hp hd hw hl
    linarith only [hs,hR,hceil,mul_le_mul_of_nonneg_right h6 (show 0≤R by linarith)]
  have ll : (P:ℝ)*L ≤ (L:ℝ)^3 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP) (Nat.cast_nonneg L)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide))
  push_cast
  calc
    _ = 2 * (1+((⌈(peak L m d e)^z*(L:ℝ)^r⌉₊:ℕ):ℝ)) * (P*L^g*m) := by ring
    _ ≤ (L*R) * (P*L^g*m) := mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = ((P:ℝ)*L) * (R*L^g*m) := by ring
    _ ≤ (L:ℝ)^3 * (R*L^g*m) := mul_le_mul_of_nonneg_right ll (by positivity)
    _ = _ := by
      unfold weight costPower R
      rw [pow_add _ (g+3) _,pow_add _ g 3]
      ring

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Node
section

/-! Supply row extensions at the requested capacity. The three physical child calls and both directions use the same list of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open Branch (unitCost base ordinary_bound)
variable (env : Context V T table t K e L m d α)
include env

theorem internal (hX : complete X (tolerance α L/8)) (x : Input L M u s w) (h : M≤m) (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork X T M u w (pack (L^2) L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by
  obtain ⟨a,b,r,c⟩ := clocks env
  obtain ⟨G,R,θ,g,v⟩ := bank env x h
  have y : (M:ℝ)≤Real.exp (2*L) := (Nat.cast_le.mpr h).trans
    (env.bounded.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])))
  exact node env.printed env.ordered a x hX env.accuracy b ((Nat.cast_le.mpr h).trans c)
    (dimension env x h) g v y r hδ hη

theorem payment (X : Family) (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork X T M u w z E F)
      (J+j+Branch.base*(M*unitCost e L)+calls X L M u w)
      (X₀+Y+4*(M*unitCost e L)) (peak L m d e) := by
  intro z
  have g := Paid.gates (joinBank table (L^2)) (X (2*delta L u*width M u w) (width M u w)).2 (peak L m d e)
  have b := fork_charge (X:=X) (E:=E) (F:=F) x ((Nat.cast_le.mpr h).trans (clocks env).2.2.2)
    (ledger env x h hw) he hf g
  have f := ordinary_bound env.large (h.trans env.finite) e
  have a := Permutation.power (M:=M) (a:=e) (e:=e)
    (show 1≤L^2 from Nat.pow_pos (by have := env.large;omega)) (by omega)
  unfold Permutation.scale at a
  rw [← pow_mul L 2 (e+8)] at a
  unfold z
  apply Permutation.price b.1
  · unfold calls unitCost
    omega
  · unfold unitCost
    omega

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Encoders
section

/-! Four concrete generated services suffice for all nonrecursive pieces of the rectangular encoder. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
open RecursiveTransform.Front (ordinary ordinary_print)

def tag (d v N : ℕ) := Nat.pair v (Lane.address (d*v) d N)
def depthAt (q : ℕ) := Lane.measure q.unpair.2
def count (q : ℕ) := Lane.sizeN q.unpair.2
def scale (q : ℕ) := Lane.sizeD q.unpair.2

theorem tag_fast {w : ℕ → ℕ} (hd : Fast f) (hv : Fast g) (hn : Small w) :
    Fast (fun x => tag (f x) (g x) (w x)) :=
  binaryPair_fast hv (Lane.address_fast (nprod hd hv) hd hn)

theorem count_fast : Fast count := Lane.sizeN_fast.comp TMPair.unpair.snd
theorem scale_fast : Fast scale := Lane.sizeD_fast.comp TMPair.unpair.snd
theorem precision_small : Small depthAt := Lane.measure_small.comp TMPair.unpair.snd
theorem large (q : ℕ) : 2≤count q := Lane.sizeN_pos _
theorem wide (q : ℕ) : 2≤scale q := Lane.sizeD_pos _
theorem positive (q : ℕ) : 1≤count q := (by decide : 1≤2).trans (large q)

def parts (q : ℕ) := Lane.pieces (large q) (scale q) q.unpair.1 (depthAt q)
def columns (q : ℕ) := ordinary (large q) (wide q) (Lane.denominator (depthAt q))

def encoders : List Machine :=
  [columns,fun q => (parts q).init,fun q => (parts q).middle,fun q => (parts q).swap]

theorem encoder_print : ∀ U ∈ encoders, Printed U := by
  intro U h
  simp only [encoders,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ordinary_print count_fast scale_fast (Lane.denom_fast precision_small) large wide
  · exact Top.create_print count_fast scale_fast TMPair.unpair.fst positive
  · exact CutWords.middle_print count_fast scale_fast TMPair.unpair.fst
      (Lane.denom_fast (precision_small.add (Small.const 1))) large
  · exact Exchange.printed count_fast scale_fast positive

def partWord (q : ℕ) (u : Word) :=
  rectangleWord (count q) (scale q) (atom 0 q) (atom 1 q) (atom 2 q) (atom 3 q) u

theorem part_write {u : ℕ → Word} (hf : Fast f) (hu : WritesWord u) :
    WritesWord (fun x => partWord (f x) (u x)) := by
  intro o b ho hb
  exact rectangle_write (count_fast.comp hf) (scale_fast.comp hf)
    (literal (fast_const 0) hf) (literal (fast_const 1) hf)
    (literal (fast_const 2) hf) (literal (fast_const 3) hf) hu ho hb

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Time
section

/-! Run the actual forward circuit at the binary public precision, including integer ceilings. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RowCircuitGenerator (clock depth ticks valid natural eps logSize factor)
open FourierSchur.Uniform (Instance)
open Recursion (weight)
open RecursionNode (Weighted charges)
variable {x : Instance} {P g r : ℕ} {z : ℝ}

def selected (T : Machine) (K : ℕ) (x : Instance) :=
  forward T (clock K x) (depth K x) 1 (natural x) (RowCircuitGenerator.width x)

def budget (K P : ℕ) := max 100 (max K P)

theorem adjusted {U : ℕ} (h : U=budget K P) (hx : valid x) :
    enough K (clock U x) (depth U x) 1 ∧ x.1 ≤ 2^depth U x ∧
    (x.1:ℝ) ≤ Real.exp (clock U x) ∧ gap 1 (clock U x) ≤ eps x ∧
    100≤clock U x ∧ P≤clock U x := by
  obtain ⟨_,he,_,he',_⟩ := RowCircuitGenerator.capacity U hx
  obtain ⟨_,hl,_⟩ := RowCircuitGenerator.ticks_bounds U hx
  have hn := (RowCircuitGenerator.valid_iff x).mp hx
  have ll : U≤ticks U x := by unfold ticks;omega
  have hk : 100≤U ∧ K≤U ∧ P≤U := by rw [h];unfold budget;omega
  have ha : (x.1:ℝ)≤Real.exp (ticks U x) := by
    have a := (RowCircuitGenerator.precision hx).1
    apply le_trans _ ((Real.log_le_iff_le_exp
      (by have hh : 0<x.1 := by omega
          exact div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hh)) a : 0<2*(x.1:ℝ)/eps x)).mp hl)
    rw [le_div_iff₀ a]
    nlinarith [(RowCircuitGenerator.precision hx).2,Nat.cast_nonneg (α:=ℝ) x.1]
  obtain ⟨h₁,h₂,_⟩ := room (by norm_num : (0:ℝ)<1)
    (by rw [Nat.ceil_one];omega : ⌈(1:ℝ)⌉₊≤ticks U x) (by omega) ha
  have hc : U≤clock U x := by unfold RowCircuitGenerator.clock;omega
  exact ⟨⟨by omega,h₁⟩,h₂,he,he',by omega,by omega⟩

theorem paid_selected (hp : 0≤z) (h : Device T table K e P g)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges z ((L:ℝ)^r)))
    (hx : valid x) :
    let U := budget K P
    let C := selected T U x
    accepts C x.1 (RowCircuitGenerator.width x) (eps x) ∧
    (C.2.length:ℝ) ≤ weight z x.1 x.2.1 * (clock U x:ℝ)^(costPower e g r z) := by
  intro U C
  obtain ⟨hl,hm,he,hε,hu,hP⟩ := adjusted (K:=K) (P:=P) rfl hx
  obtain ⟨hd,hw,hx',_⟩ := RowCircuitGenerator.cap hx
  have k2 := hl.1.trans (Nat.le_self_pow (by decide : 2≠0) _)
  unfold C selected
  rw [hx',← RowCircuitGenerator.weight_cap hx z]
  refine ⟨weaken (iterate h zero_lt_one hl hm hd hw he) hε,?_⟩
  have h' := length_induction h zero_lt_one hl hm hd hw he hp (by positivity)
    (hb _ hu k2) le_rfl
  exact (Nat.cast_le.mpr h').trans (cost_pay hp hd hw (by omega) hP)

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Costs
section

/-! Costs at the leaves and at the row split with the available local installations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable (env : Context V T table t K e L m d α) (pr : Rate C c e L D)
include pr
include env

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α [.leaf s w]
      (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)) s w := by
  have hu : usable L m d := (usable_iff ..).mpr
    ⟨env.large,env.positive,env.narrow,env.finite⟩
  have hl := env.large
  have v := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1 _ hq
  have a := (RecursionNode.geometry _ v).2.2.2.2
  obtain ⟨hd,he,hf⟩ := Splice.leaf_case pr.cheap pr.exponent hu env.bounded
    (clocks env).2.1 hq ⌈α⌉₊ 0
  refine ⟨?_,by omega,tolerance α L,(Real.exp_pos _).le,?_,he⟩
  · apply relaxation (Paid.gates _ _ _)
    · refine hf.trans ?_
      rw [bill,load_one,Site.cap,mul_comm (Splice.baseFee C),Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ pr.leaf).trans (Nat.le_add_right _ _)
    · omega
  · have g : 0≤gap α L := (Real.exp_pos _).le
    exact (Branch.local_error α L).trans ((by linarith : gap α L ≤ 8*gap α L).trans
      (allowance_one a _ _))

theorem split_paid (hc : sameChild X d) (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Issued X (joinBank table (L^2)) L m D (peak L m d e) xs E)
    (b : Issued X (joinBank table (L^2)) L m D (peak L m d e) ys F) :
    Issued X (joinBank table (L^2)) L m D (peak L m d e)
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) := by
  have g := payment env X (E:=E) (F:=F) x (min_le_left ..) hw a b
  have h := row_bill pr (min m (s*w))
  refine relaxation g.1 ?_ ?_
  · rw [bill_append,bill_append]
    have f : bill X L m D [.extend u s w] =
        min m (s*w)*D + calls X L (min m (s*w)) u w := by
      rw [bill,row_load,debit_row hc L m u s w hw]
    rw [f]
    omega
  · rw [RecursionNode.load_append,RecursionNode.load_append,row_load,Nat.add_mul,Nat.add_mul]
    omega

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Cells
section

/-! Decoding the same three child appearances, two reversed, in a fixed service table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Direct.Explicit
variable {l : List Machine} {read : Token → List ℕ} {u : Word}

def Standard (l : List Machine) (read : Token → List ℕ) :=
  ∀ q i o b, i<l.length → read (b,o,i,q) = [slot (b,o,i,q)]

theorem first_four {U : Machine} (h : Standard (encoders++l) read)
    (q : ℕ) (hi : i<4) (he : encoders.getD i Splice.small = U) :
    Represents (machine (encoders++l)) read (atom i q) (U q) := by
  apply primitive (U:=U)
  · have h' : i<encoders.length := hi
    simpa only [List.getD,List.getElem?_append_left h'] using he
  · exact fun o b => h q i o b (by rw [List.length_append];exact hi.trans_le (Nat.le_add_right _ _))

theorem decoded (h : Standard (encoders++l) read) (q : ℕ)
    (hu : Represents (machine (encoders++l)) read u F) :
    Represents (machine (encoders++l)) read (partWord q u)
      (cell (large q) (wide q) q.unpair.1 (depthAt q) F) := by
  apply represents_cell
  · exact first_four (U:=columns) h q (by decide : 0<4) rfl
  · exact first_four (U:=fun x => (parts x).init) h q (by decide : 1<4) rfl
  · exact first_four (U:=fun x => (parts x).middle) h q (by decide : 2<4) rfl
  · exact first_four (U:=fun x => (parts x).swap) h q (by decide : 3<4) rfl
  · exact hu

theorem at_tag (h : Standard (encoders++l) read) (d v N : ℕ)
    (hu : Represents (machine (encoders++l)) read u (X (d*v) v)) :
    Represents (machine (encoders++l)) read (partWord (tag d v N) u) (rectangle X N d v) := by
  have e := decoded h (tag d v N) hu
  have rule (n a y t : ℕ) (hn : 2≤n) (ha : 2≤a) (en : n = max 2 (d*v))
      (ea : a = max 2 d) (ey : y = v) (et : t = N) :
      cell hn ha y t (X (d*v) v) = rectangle X N d v := by
    subst n a y t
    rfl
  rw [rule _ _ (tag d v N).unpair.1 (depthAt (tag d v N)) (large (tag d v N)) (wide (tag d v N)) (by simp [count,tag,Lane.sizeN,Lane.address])
    (by simp [scale,tag,Lane.sizeD,Lane.address]) (by simp [tag])
    (by simp [depthAt,tag,Lane.measure,Lane.address,Nat.clog_pow _ _ (by decide : 1<2)])] at e
  exact e

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Padded
section

/-! Print the full output register on every input and pay for traversal by cancelling gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}

def spare (M₀ : Instance → Box) (x : Instance) := (M₀ x).1 + registers 0
abbrev span (M₀ : Instance → Box) (x : Instance) := W x.1 + spare M₀ x

theorem pad_fit (M₀ : Instance → Box) (x : Instance) :
    registers 0 ≤ span M₀ x := by unfold span spare;omega

theorem source_fit (M₀ : Instance → Box) (x : Instance) :
    (M₀ x).1 ≤ span M₀ x := by unfold span spare;omega

def release (M₀ : Instance → Box) (x : Instance) : Circuit (span M₀ x) :=
  padding (pad_fit M₀ x) (natural x) ++ widen (source_fit M₀ x) (M₀ x).2

theorem release_length (M₀ : Instance → Box) (x : Instance) :
    (release M₀ x).length = 2*natural x + (M₀ x).2.length := by
  rw [release,List.length_append,padding_size,widen_length]

theorem release_action (hx : valid x) (hc : accepts (M₀ x) x.1 (RowCircuitGenerator.width x) (eps x))
    (u v : Space (W x.1)) (hu : (GateBounds.narrow Main.data x.1 x.2.1).valid u v) (hn : ‖u‖=1) :
    ‖run (release M₀ x) (clean _ (spare M₀ x) u) - clean _ (spare M₀ x) v‖ ≤ eps x := by
  obtain ⟨hw,h⟩ := hc
  obtain ⟨y,hy,h₀,h₁⟩ := hu
  have hd : RowCircuitGenerator.width x = min x.2.1 x.1 := if_pos hx
  have step := h u v ⟨y,fun l hc => hy l (fun h => hc (by rw [hd]; exact le_min h (GateBounds.all_width l))),h₀,h₁⟩ hn
  have c := source_fit M₀ x
  have eq : clean (W x.1) (spare M₀ x) = ReachPad (hw.trans c) := (ReachPad_add _).symm
  rw [eq,release,run_append]
  change ‖run (widen c (M₀ x).2) (run (padding _ _) (ReachPad _ u)) - ReachPad _ v‖ ≤ _
  rw [padding_run,← ReachPad_comp hw c,← ReachPad_comp hw c,widen_run,
    ← map_sub,LinearIsometry.norm_map]
  exact step

end FourierSchur.RecursiveCompiler.Substitution

end
end
