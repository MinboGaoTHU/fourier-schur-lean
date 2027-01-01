import FourierSchur.ExteriorPowers.ExteriorTintOperationPrint

-- Recursive Compiler Market Node
section

/-! A physically substituted branch has three actual child charges. No term for the width of the Fourier workspace is billed as a gate. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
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

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.four T lib b₀ H (pack N L M u s w))
    (he : Paid lib E.2 J X₀ H) (hf : Paid lib F.2 j Y H)
    (hg : Paid lib (X (2*delta L u*width M u w) (width M u w)).2 l Z H) :
    let z := pack N L M u s w
    Strict.UniformStop.bothWays lib (fork X T M u w z E F)
      (J+j+ordinaryCost M N b₀+3*l) (X₀+Y+4*b₀+3*Z) H := by
  intro z
  have p := (RowRecursionPrice.scale x).2.2.2
  have n := up_pos x
  have hu : u≤2*M := x.site.trans (by omega)
  have a := prepare_charge (E:=E) p n hu (min_le_left _ _) he
  have b := Ledger.linear x q (fun _ => F) (request X) hf (request_bill (X:=X) x hm hg)
  rw [fork_eq X p n]
  have g := serial (x:=prepare p n u E) (y:=lower X T z F) a b
  exact Permutation.price g (by unfold ordinaryCost;omega) (by omega)

open Branch (Setup clocks ledger bank dimension unitCost base ordinary_bound)
variable (env : Setup V T table t K e L m d α)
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

def calls (X : Family) (L M u w : ℕ) :=
  3*(X (2*delta L u * width M u w) (width M u w)).2.length

theorem payment (X : Family) (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork X T M u w z E F)
      (J+j+base*(M*unitCost e L)+calls X L M u w)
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

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Clip
section

/-! Resolve every request to exactly the contracted capacity and width in the paper. Requests outside the contraction are filled only to make the recursive function total. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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

open Direct.Explicit
open RecursionNode (capacities requestList fourierChildren)
variable {m : ℕ} {ε : ℝ}

def active (m d n v : ℕ) : Prop := 2≤n ∧ 2*n≤m ∧ v≤d
def insert (L m d : ℕ) (X : Family) : Family :=
  fun n v => if active m d n v then X n (min d n) else Binary.callAt (L^2) n

theorem cap {F : Box} (hv : v≤d) (h : accepts F n (min d n) ε) :
    accepts F n v ε := by
  obtain ⟨hw,ha⟩ := h
  refine ⟨hw,?_⟩
  rintro x y ⟨a,cut,hin,hout⟩ hn
  exact ha x y ⟨a,fun p hp => cut p (fun hh =>
    hp (le_min (hh.trans hv) (GateBounds.all_width p))),hin,hout⟩ hn

def supplied (X : Family) (m d : ℕ) (ε : ℝ) :=
  ∀ n, 2≤n → 2*n≤m → accepts (X n (min d n)) n (min d n) ε

theorem filled (ha : (B+1)*L≤((L^2:ℕ):ℝ)) (h : supplied X m d (tolerance B L/8)) :
    complete (insert L m d X) (tolerance B L/8) := by
  intro n v
  unfold insert
  by_cases hg : active m d n v
  · rw [if_pos hg]
    exact cap hg.2.2 (h n hg.1 hg.2.1)
  · rw [if_neg hg]
    exact Binary.action ha n v

theorem used (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L)
    {p : ℕ × ℕ} (hp : p ∈ requestList L m d) :
    active m d p.1 p.2 := by
  obtain ⟨a,_,b⟩ := (RecursionNode.fourier_contraction hl hd hw hm).1 p hp
  have h : p.1 ∈ capacities L m d := List.mem_map.mpr ⟨p,hp,rfl⟩
  exact ⟨a,(Nat.mul_le_mul_left 2 (RecursionNode.member_le _ _ h)).trans
    (RecursionNode.fourier_contraction hl hd hw hm).2,b⟩

theorem actual (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L)
    {p : ℕ × ℕ} (hp : p ∈ requestList L m d) (X : Family) :
    insert L m d X p.1 p.2 = X p.1 (min d p.1) := by
  rw [insert,if_pos (used hl hd hw hm hp)]

theorem occurrences (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L) (X : Family) :
    (requestList L m d).map (fun p => insert L m d X p.1 p.2) =
      (fourierChildren L m d).map (fun p => X p.1 p.2) := by
  simp only [fourierChildren,capacities,List.map_map,Function.comp_def]
  exact List.map_congr_left (fun _ hp => actual hl hd hw hm hp X)

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Six
section

/-! Count all six child gate lists with their actual widths. Removing just the two terminal blocks leaves the ordinary charge of the same halving machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

def lengths (X : Family) (p : ℕ × ℕ) := (X p.1 p.2).2.length
def total (X : Family) (L M r v : ℕ) := ((fourier L M r v).map (lengths X)).sum

theorem six (X : Family) (L M r v : ℕ) :
    total X L M r v = 3*(X (rect L M r v) v).2.length+
      3*(X (boundary L M r v) v).2.length := by
  simp only [total,RowHalvingScale.fourier,List.map_append,List.sum_append,List.map_replicate,
    List.sum_replicate,lengths,smul_eq_mul]

theorem named (X : Family) (hd : 2≤d) (hw : 1≤w) (h : d*w ≤ M) (hm : (M:ℝ)≤Real.exp N) (v : ℕ) :
    (endcap X N d w v).2.length ≤ Lane.coefficient*M*(N+2)^5 + 3*(X (d*w) v).2.length := by
  have a := Nat.le_mul_of_pos_right d hw
  have b := Nat.le_mul_of_pos_left w (by omega : 0<d)
  unfold endcap
  rw [full _ hd hw]
  exact (cell_length (hd.trans a) hd a b ((Nat.cast_le.mpr h).trans hm) _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _)

theorem clipping (X : Family) (x : Input L M r v) (hm : (M:ℝ)≤Real.exp (L^2:ℕ)) (A i : ℕ) :
    let z := job L M r v A i
    (block X 3 z).2.length+(block X 2 z).2.length ≤
      2*(Lane.coefficient*M*(L^2+2)^5)+total X L M r v := by
  have hd := (RowHalvingScale.data x).2.2.2.2.2.1
  have hv := (RowHalvingScale.cut x).2.2.2.1
  obtain ⟨_,_,_,_,a,b,_⟩ := RowHalvingScale.areas x
  have t := named X (d:=3*delta L r) (by omega) hv b hm v
  have u := named X (d:=2*delta L r) (by omega) hv a hm v
  dsimp only
  rw [block_at,block_at,six]
  unfold rect boundary
  omega

theorem net (X : Family) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    ∃ g ≤ material L M r A e + total X L M r v,
      Billed (Extended (Lock T)) (device X T z).2 g (PermutationCalls.codes L M r v A) := by
  intro z
  have cost := PermutationCalls.ledger ht ho hn x ha hB hb hs hp i PermutationPreparation.machine
    (block X 3) (block X 2) (PermutationCalls.Budget.gates _) (PermutationCalls.Budget.gates _)
  have eq : PermutationCalls.after L M r v A [] [] = PermutationCalls.codes L M r v A := by
    rw [PermutationCalls.codes_eq];rfl
  rw [eq] at cost
  have b := Permutation.removed ht ho hn x ha hB hb hs hp i
  have w := clipping X x (PermutationCalls.closing x ha hB hb hs).1 A i
  have p := Permutation.delta_device T (block X 3) (block X 2) z
  rw [Nat.add_assoc] at p
  obtain ⟨g,hg,f⟩ := Permutation.actual_goods cost.has b p.le
  refine ⟨g,hg.trans ?_,f⟩
  unfold material
  dsimp only [z] at w ⊢
  omega

theorem tariff (X : Family) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device X T (job L M r v A i)
    let b := constant * scale M (L^2) e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (b + total X L M r v) (scale M (L^2) e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by
  intro u b
  have p := Permutation.equipped h hn x ha hB hb
  obtain ⟨g,hg,q⟩ := net X ht ho hn x ha hB hb p hp i
  have f := (Permutation.coverage ho hn x ha hB hb p).expand q
  have eq : ((PermutationCalls.codes L M r v A).map (fun _ => M*(L^2)^e)).sum =
      Permutation.area L M r A e := by
    rw [List.map_const',List.sum_replicate,Permutation.label_count,smul_eq_mul]
    rfl
  rw [eq] at f
  obtain ⟨a,c⟩ := Permutation.budget x ha hB hb e
  exact Permutation.price (X:=u) f (by unfold b;omega) c

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Orient
section

/-! Both permutation calls in each signed transposition and the final inverse share the same substituted children. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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

def portFee (X : Family) (L M r w e : ℕ) :=
  Permutation.constant*(M*L^(2*(e+8))) + total X L M r w

def siteFee (X : Family) (L M r w e : ℕ) :=
  portFee X L M w r e + portFee X L M r w e + (SignPost.cost M+SignSort.preCost M)

def orient (X : Family) (T : Machine) (q : ℕ) (E : Cell) :=
  steps q E (device X T (exchanged q)) (device X T q)

theorem orient_print (hX : printed X) (ht : Printed T) (hu : Printed U) :
    Printed (fun q => orient X T q (U q)) :=
  SignedTransposition.steps_print (E:=U) (P:=fun q => device X T (exchanged q)) (Q:=device X T) hu ((device_print hX ht).reindex exchanged_fast)
    (device_print hX ht)

theorem site_port (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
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

theorem oriented (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (y : Input L M w r) (hw : w ≤ d) (hr : r ≤ d)
    (i : ℕ) (he : Enc E M w r (by have := (RowHalvingScale.data y).2.2.1; omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J k (peak L M d e)) :
    let z := orient X T (job L M r w ⌈a⌉₊ i) E
    Enc z M r w (by have := (RowHalvingScale.data x).2.2.1; omega)
      (δ+gap a L+gap a L) ∧
    bothWays (joinBank table (L^2)) z (J+siteFee X L M r w e)
      (k+2*(M*L^(2*(e+8)))) (peak L M d e) := by
  have h₁ := (RowHalvingScale.data x).2.2.1
  have h₂ := (RowHalvingScale.data y).2.2.1
  obtain ⟨f,p⟩ := site_port ht ho h hX ha hB hx hL x hw i
  rw [Nat.mul_comm] at hx
  obtain ⟨g,q⟩ := site_port ht ho h hX ha hB hx hL y hr i
  dsimp only [orient]
  rw [exchanged_job]
  refine ⟨SignedTransposition.steps_port L r w ⌈a⌉₊ i h₁ h₂ (e:=E)
    (a:=device X T (job L M w r ⌈a⌉₊ i)) (b:=device X T (job L M r w ⌈a⌉₊ i))
    he (fun z => (g z).1) (fun z => (f z).1),?_⟩
  have hf := steps_paid (E:=E) (P:=device X T (job L M w r ⌈a⌉₊ i))
    (Q:=device X T (job L M r w ⌈a⌉₊ i)) L r w ⌈a⌉₊ i M hp q p
  apply Permutation.price hf
  · unfold siteFee;omega
  · omega

def close (X : Family) (T : Machine) (q : ℕ) (E : Cell) := Splice.terminal E (device X T q)

theorem close_print (hX : printed X) (ht : Printed T) (hu : Printed U) :
    Printed (fun q => close X T q (U q)) := by
  have hf := device_print hX ht
  have hr : Printed (fun q => directed (device X T q) true) :=
    ⟨hf.1,hf.2.2,TMAdjoint.uniform_dagger hf.2.2⟩
  exact chain_printed hu hr

theorem closing (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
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

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Sweep
section

/-! At every step the terminal branch stays direct. Every internal node uses the same supplied Fourier family for signed permutations and row cuts. -/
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

def debit (X : Family) (L m : ℕ) (xs : List Site) :=
  ((xs.flatMap (Site.requests L m)).map (lengths X)).sum

theorem debit_append (L m : ℕ) (xs ys : List Site) :
    debit X L m (xs++ys) = debit X L m xs + debit X L m ys := by
  simp [debit]

def sameChild (X : Family) (d : ℕ) :=
  ∀ n v w, v≤d → w≤d → X n v = X n w

theorem common (L m d : ℕ) (X : Family) : sameChild (insert L m d X) d := by
  intro n v w hv hw
  simp only [insert,active,hv,hw]

theorem debit_row (hc : sameChild X d) (L m u s w : ℕ) (hw : w≤d) :
    debit X L m [.extend u s w] = calls X L (min m (s*w)) u w := by
  simp [debit,Site.requests,RowRecursionPrice.fourier,RowRecursionPrice.boundary,
    calls,lengths,List.replicate_succ]
  have he := hc (2*delta L u * width (min m (s*w)) u w)
    (width (min m (s*w)) u w) w ((min_le_left _ _).trans hw) hw
  rw [he]
  omega

theorem debit_perm (L m u w : ℕ) (b : Bool) :
    debit X L m [.perm u w b] = total X L (min m (u*w)) u w := by
  cases b <;> simp [debit,Site.requests,total]

theorem debit_turn (h : r<w) (L m : ℕ) :
    debit X L m (convertPair r w) =
      total X L (min m (r*w)) w r + total X L (min m (r*w)) r w := by
  have e : convertPair r w = [.perm w r true] ++ [.perm r w false] := by
    simp only [convertPair,if_pos h,List.cons_append,List.nil_append]
  simp only [e,debit_append,debit_perm,Nat.mul_comm w r]

def turn (X : Family) (T : Machine) (L m A s w : ℕ) (E : Cell) :=
  if s<w then orient X T (job L (min m (s*w)) s w A 0) E else E

def split (X : Family) (T : Machine) (L m s w u : ℕ) (E F : Cell) :=
  let M := min m (s*w)
  fork X T M u w (InteractionLayerNext.Rows.pack (L^2) L M u s w) E F

def compile (X : Family) (T : Machine) (L m A : ℕ) : ℕ → ℕ → ℕ → Cell :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → Cell) (fun _ _ => ⟨0,[]⟩) fun _ recCall s w =>
    if s ≤ (L^5)^2 then Splice.leaf (job L (min m (s*w)) s w A 0)
    else
      let u := up s 2
      let p := s-u+2*up u (L^5)
      let v := width (min m (s*w)) u w
      let E := recCall (max u w) (min u w)
      let F := recCall (max p v) (min p v)
      split X T L m s w u (turn X T L m A u w E) (turn X T L m A p v F)

def circuit (X : Family) (T : Machine) (L m w A : ℕ) :=
  let z := job L m m w A 0
  if m ≤ (L^5)^4 then directed (Splice.small z) true
  else close X T z (compile X T L m A (12*L) m w)

def bill (X : Family) (L m D : ℕ) (xs : List Site) := load m xs*D+debit X L m xs

def Issued (X : Family) (lib : Library) (L m D : ℕ) (H : ℝ) (xs : List Site) (E : Cell) :=
  Paid lib E.2 (bill X L m D xs) (load m xs*D) H

def Sound (X : Family) (lib : Library) (L m D : ℕ) (H α : ℝ) (xs : List Site) (E : Cell) (s w : ℕ) :=
  Issued X lib L m D H xs E ∧ ∃ (hs : 1≤s) (δ : ℝ), 0≤δ ∧ δ≤fee L m α xs ∧
    Enc E (min m (s*w)) s w hs δ

theorem bill_append (L m D : ℕ) (xs ys : List Site) :
    bill X L m D (xs++ys) = bill X L m D xs + bill X L m D ys := by
  simp only [bill,RecursionNode.load_append,debit_append,Nat.add_mul]
  omega

theorem relaxation {x y : ℕ} (h : Paid lib E.2 x y H)
    (hx : x ≤ bill X L m D xs) (hy : y ≤ load m xs*D) :
    Issued X lib L m D H xs E :=
  (Permutation.price (X:=E) h hx hy).1

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Costs
section

/-! Combine the true lists of direct children with the tensor payment. Signed transpositions use both permutation bills. -/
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

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include pr

theorem signed (h : s<w) (hn : 1≤m) (hm : m≤4^L) (hl : 100≤L)
    (ha : 1≤s) :
    siteFee X L (min m (s*w)) s w e ≤ bill X L m D (convertPair s w) := by
  let M := min m (s*w)
  have hp : 1≤M := le_min hn (Nat.mul_pos ha (by omega : 0<w))
  have z := Branch.sign_bound hp hl ((min_le_left m (s*w)).trans hm) e
  have a := Nat.mul_le_mul_left M pr.turn
  rw [Nat.add_mul,mul_add,mul_left_comm M Permutation.constant,mul_left_comm M 400000000] at a
  have b := perm_cost pr M
  rw [bill,turn_load h,debit_turn h,Nat.mul_assoc]
  unfold siteFee portFee
  unfold unitCost at z a b
  unfold M at *
  omega

theorem root_cost (hm : 1≤w) (m : ℕ) :
    portFee X L m m w e ≤ bill X L m D [.perm m w true] := by
  have a := perm_cost pr m
  rw [bill,load_one,debit_perm,Site.cap,min_eq_left (Nat.le_mul_of_pos_right m hm)]
  exact Nat.add_le_add_right a _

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
    (Branch.clocks env).2.1 hq ⌈α⌉₊ 0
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

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Induct
section

/-! The two levels of accuracy account separately for real and rounded exponents. The induction uses actual gates at every conversion and row site. -/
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

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include env hX

theorem flip (x : RowHalvingScale.Input L M s w) (y : RowHalvingScale.Input L M w s)
    (hw : w≤d) (hs : s≤w) (hm : M≤m)
    (he : Enc E M w s (by have := (RowHalvingScale.data y).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 j k (peak L m d e)) :
    let z := orient X T (job L M s w ⌈α⌉₊ 0) E
    Enc z M s w (by have := (RowHalvingScale.data x).2.2.1;omega) (δ+gap α L+gap α L) ∧
    bothWays (joinBank table (L^2)) z (j+siteFee X L M s w e)
      (k+2*(M*unitCost e L)) (peak L m d e) := by
  have a := hw.trans env.narrow
  have h₁ := (RowHalvingScale.data x).2.2.1
  have h₂ := (RowHalvingScale.data y).2.2.1
  obtain ⟨f,p⟩ := site_port env.printed env.ordered env.loaded hX.2.1 env.accuracy (B:=2) (by norm_num)
    (Branch.area env (hs.trans a) a) env.clock x hw 0
  obtain ⟨g,q⟩ := site_port env.printed env.ordered env.loaded hX.2.1 env.accuracy (B:=2) (by norm_num)
    (Branch.area env a (hs.trans a)) env.clock y (hs.trans hw) 0
  dsimp only [orient]
  rw [SignedTransposition.exchanged_job]
  refine ⟨SignedTransposition.steps_port L s w ⌈α⌉₊ 0 h₁ h₂ (e:=E)
    (a:=device X T (job L M w s ⌈α⌉₊ 0)) (b:=device X T (job L M s w ⌈α⌉₊ 0))
    he (fun z => (g z).1) (fun z => (f z).1),?_⟩
  have u := Splice.steps_paid (E:=E) (P:=device X T (job L M w s ⌈α⌉₊ 0))
    (Q:=device X T (job L M s w ⌈α⌉₊ 0)) L s w ⌈α⌉₊ 0 M hp
      (Splice.raise_peak q (peak_mono hm)) (Splice.raise_peak p (peak_mono hm))
  apply Permutation.price u
  · unfold siteFee;omega
  · unfold unitCost;omega

include pr

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E u w)
    (b : Sound X (joinBank table (L^2)) L m D (peak L m d e) α ys F
      (RowRecursionPrice.rows L u s) (width (min m (s*w)) u w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) s w := by
  obtain ⟨p₁,hu,δ,hδ,he,hE⟩ := a
  obtain ⟨p₂,hv,η,hη,hf,hF⟩ := b
  have hs := x.extend
  have r : RowRecursionPrice.rows L u s ≤ s := Nat.sub_le _ _
  have v : width (min m (s*w)) u w ≤ w := min_le_left ..
  have z := internal env hX.1 (E:=E) (F:=F) x (min_le_left ..) hδ hη
  have l : 0≤tolerance α L := (Real.exp_pos _).le
  refine ⟨split_paid (X:=X) env pr hX.2.2 x hw p₁ p₂,by omega,δ+(6*tolerance α L+tolerance α L+η),
    by positivity,?_,z ?_ ?_⟩
  · have n : 1≤(Site.extend u s w).cap m := (RowRecursionPrice.scale x).2.2.2
    have g := allowance_one n α L
    have h := Branch.local_error α L
    rw [fee_append,fee_append]
    linarith
  · rw [Branch.clip hs.le le_rfl]
    exact hE
  · rw [Branch.clip r v]
    exact hF

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E (max s w) (min s w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (xs++convertPair s w)
      (turn X T L m ⌈α⌉₊ s w E) s w := by
  by_cases h : s<w
  · have hl := env.large
    obtain ⟨x,y⟩ := Splice.pair_inputs (by omega : 2≤L) h hv
    have u := hv (.perm s w false) (by simp [convertPair,h])
    have hw : w≤d := u.2.1
    have g := (RecursionNode.geometry _ u).2.2.2.2
    rw [max_eq_right h.le,min_eq_left h.le] at ha
    obtain ⟨hp,hr,δ,hδ,he,ha⟩ := ha
    rw [Nat.mul_comm w s] at ha
    obtain ⟨v,b⟩ := flip env hX (E:=E) x y hw h.le (min_le_left _ _) ha hp
    have hu := (RowHalvingScale.data x).2.2.1
    have hz : 0≤gap α L := (Real.exp_pos _).le
    rw [turn,if_pos h]
    refine ⟨?_,by omega,δ+gap α L+gap α L,by positivity,?_,v⟩
    · apply relaxation b.1
      · rw [bill_append]
        exact Nat.add_le_add_left (signed (X:=X) pr h (env.positive.trans env.narrow)
          env.finite hl (by omega)) _
      · rw [RecursionNode.load_append,turn_load h,Nat.add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (perm_tensor pr _)) _
    · rw [fee_append,add_assoc]
      exact add_le_add he (turn_error h g _ _)
  · have z := le_of_not_gt h
    simpa only [turn,convertPair,if_neg h,List.append_nil,max_eq_left z,min_eq_right z] using ha

theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (sites L m j s v)
      (compile X T L m ⌈α⌉₊ j s v) s v := by
  have hl := env.large
  have good := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  induction plan with
  | @leaf j s v hv ho hm hw hs =>
    simp only [sites,compile,if_pos hs] at mem ⊢
    exact leaf_ok (X:=X) env pr (mem _ (by simp))
  | @node j s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    have x : RowRecursionPrice.Input L (min m (s*v)) u s v :=
      ⟨by omega,hc.transposeUpper.1,hc.rowCut.2.2.1,hc.rowCut.2.2.2.1,
        hc.transposeUpper.2,hc.rowCut.2.2.2.2,min_le_right _ _⟩
    have hy : RowRecursionPrice.rows L u s = p := (RowRecursionPrice.cut_ok x).2.2.2.2.2.1.trans hp.symm
    have hz : width (min m (s*v)) u v = w := hw'.symm
    simp only [sites,compile,if_neg (not_le.mpr hs),← hu,← hp,← hw',hz] at mem ⊢
    have f := iha (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have g := ihb (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have e := turn_ok env pr hX (s:=u) (w:=v)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) f
    have k := turn_ok env pr hX (s:=p) (w:=w)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) g
    refine split_ok env pr hX x hw e ?_
    rw [hy,hz]
    exact k

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Root
section

/-! Boundary cases and the final signed permutation for a root with the supplied subroutines. -/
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

def Result (X : Family) (lib : Library) (L m d D : ℕ) (H α : ℝ) (E : Cell) :=
  let xs := RecursionNode.program L m d
  Issued X lib L m D H xs E ∧
  ∃ ht : RectRegisters.W m ≤ E.1,
    Direct.Explicit.Restricted.Action (F:=directed E true) d ht (fee L m α xs)

theorem bill_inverse (h : E.2.length ≤ bill X L m D xs) :
    Issued X lib L m D H xs (directed E true) := by
  have p : Paid lib (directed E true).2 E.2.length 0 H := (Paid.gates lib E.2 H).dagger
  exact relaxation (E:=directed E true) p h (Nat.zero_le _)

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem small_root (h : m ≤ (L^5)^4) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by
  let E := Splice.small (job L m m d ⌈α⌉₊ 0)
  have hl := env.large
  have hm := env.positive.trans env.narrow
  obtain ⟨hc,a,f⟩ := Splice.direct_case pr.cheap (by omega) h (Branch.clocks env).2.1 d ⌈α⌉₊ 0
  simp only [Result,circuit,RecursionNode.program,if_pos h]
  refine ⟨?_,a,direct_inverse (E:=E) a f ?_⟩
  · apply bill_inverse (E:=E)
    refine hc.trans ?_
    rw [bill,load_one,Site.cap,mul_comm C m,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ pr.small).trans (Nat.le_add_right ..)
  · have z := allowance_one (m:=m) (q:=.small) hm α L
    have a := Branch.local_error α L
    have b : 0≤gap α L := (Real.exp_pos _).le
    linarith

variable (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include hX

theorem large_root (h : (L^5)^4 < m) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by
  have hl := env.large
  have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega : 4≤L) _)
  obtain ⟨a,pl⟩ := Encoding.plan_exists hb env.positive env.narrow le_rfl le_rfl
    (Encoding.logarithmic_depth (by omega) env.narrow env.finite)
  have q := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  simp only [RecursionNode.program,if_neg (not_le.mpr h)] at q
  have r := Splice.valid_perm (by omega : 2≤L) (q (.perm m d true) (by simp))
  have k : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m env.positive)
  rw [k] at r
  obtain ⟨p,b,δ,hδ,g,e₁⟩ := induction_tree env pr hX pl (by
    intro j hj
    simp only [RecursionNode.program,if_neg (not_le.mpr h)]
    exact List.mem_append_left _ hj)
  rw [k] at e₁
  obtain ⟨⟨hw,hw'⟩,f⟩ := closing env.printed env.ordered env.loaded hX.2.1 env.accuracy
    (B:=2) (by norm_num) (Branch.area env le_rfl env.narrow) env.clock r 0
    (E:=compile X T L m ⌈α⌉₊ (12*L) m d) e₁ p
  simp only [Result,circuit,RecursionNode.program,if_neg (not_le.mpr h)]
  refine ⟨?_,hw,?_⟩
  · refine relaxation f.1 ?_ ?_
    · rw [bill_append]
      exact Nat.add_le_add_left (root_cost (X:=X) pr env.positive _) _
    · rw [RecursionNode.load_append,load_one,Site.cap,k,Nat.add_mul]
      exact Nat.add_le_add_left (perm_tensor pr _) _
  · intro x y z n
    apply (hw' x y z n).trans
    rw [fee_append]
    have hm : 1≤(Site.perm m d true).cap m := by
      rw [Site.cap,k]
      exact env.positive.trans env.narrow
    have a := allowance_one hm α L
    have b : 0≤gap α L := (Real.exp_pos _).le
    linarith

theorem root :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by
  rcases le_or_gt m ((L^5)^4) with h|h
  · exact small_root (X:=X) env pr h
  · exact large_root env pr hX h

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Invoke
section

/-! Contraction with multiplicity and exact accounting for the substitution by capacity. No Fourier child outside the shrinking list is needed. -/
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

open RecursionNode (fourierChildren requestList schedule valid_children)
open Direct.Explicit

def volume (X : Family) (L m d : ℕ) := ((fourierChildren L m d).map (lengths X)).sum

theorem volume_eq (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L) (X : Family) :
    volume X L m d = debit (insert L m d X) L m (RecursionNode.program L m d) := by
  have g := congrArg (fun l : List Cell => (l.map (fun x => x.2.length)).sum)
    (occurrences hl hd hw hm X)
  simp only [List.map_map,Function.comp_def] at g
  exact g.symm

def charge (X : Family) (T : Machine) (table : ℕ → ℕ → ℕ → Library) (e P g L m d : ℕ) (α : ℝ) :=
  let z := circuit (insert L m d X) T L m d ⌈α+4⌉₊
  let b := P*m*L^g
  let req := fourierChildren L m d
  Inverse z m d (gap α L) ∧
    bothWays (joinBank table (L^2)) z (b+volume X L m d) b (peak L m d e) ∧
    (∀ x ∈ req, 2≤x.1 ∧ x.1<m ∧ 1≤x.2 ∧ x.2=min d x.1) ∧
    req.length = (requestList L m d).length ∧ 2*(req.map Prod.fst).sum≤m

theorem strengthen (ha : 0<α) (hl : 1≤L) {β : ℝ} (hβ : β ≤ α+5) :
    gap (α+9) L ≤ tolerance β L/8 := by
  have he : (8:ℝ) ≤ Real.exp 3 := by
    have g : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have u := pow_le_pow_left₀ (by norm_num) g 3
    rw [← Real.exp_nat_mul] at u
    norm_num at u
    exact u
  have h : (1:ℝ)≤L := by exact_mod_cast hl
  unfold gap tolerance
  rw [le_div_iff₀ (by norm_num)]
  apply (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem supply (env : Setup V T table t K e L m d (α+4)) (ha : 0<α)
    (hX : supplied X m d (gap (α+9) L)) :
    complete (insert L m d X) (tolerance (α+4) L/8) ∧
      complete (insert L m d X) (tolerance ⌈α+4⌉₊ L/8) ∧ sameChild (insert L m d X) d := by
  have hl := env.large
  have a : (⌈α+4⌉₊:ℝ) ≤ α+5 := by
    linarith [Nat.ceil_lt_add_one (show (0:ℝ)≤α+4 by linarith)]
  have h {β : ℝ} (hb : β ≤ α+5) : supplied X m d (tolerance β L/8) :=
    fun n hn hm => weaken (hX n hn hm) (strengthen ha (by omega) hb)
  have p := (Permutation.stages env.clock).2.1
  exact ⟨filled (Branch.clocks env).2.1 (h (by linarith)),
    filled (Permutation.clock (by norm_num : (0:ℝ)≤2) p) (h a),common L m d X⟩

theorem invoke (env : Setup V T table t K e L m d (α+4)) (ha : 0<α)
    (hc : Splice.cheap C c) (h : 10≤c) (hX : supplied X m d (gap (α+9) L)) :
    charge X T table e (5185*multiplier C) (degree e c+2) L m d α := by
  have hl := env.large
  have pr := rate hc h (by omega : 1≤L) e
  obtain ⟨f,hw,g⟩ := root env pr (supply env ha hX)
  have z := (schedule (by omega : 4≤L) env.positive env.narrow env.finite).2
  have b := sum_bound z e c C
  obtain ⟨_,q,w,p⟩ := valid_children hl env.positive env.narrow env.finite
  refine ⟨action hw g (reserve hl env.bounded z _),?_,q,w,p⟩
  apply Permutation.price f
  · rw [volume_eq hl env.positive env.narrow env.finite]
    exact Nat.add_le_add_right b _
  · exact b

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Depth
section

/-! One binary precision controls all recursion levels. Each depth consumes nine units of error exponent and every genuine child has at most half the capacity. -/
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

open Direct.Explicit
open RecursionNode (fourierChildren)

def enough (K L j : ℕ) (α : ℝ) :=
  K≤L ∧ 2000+64*(α+9*j)≤(L:ℝ)

theorem here (h : enough K L j α) (ha : 0<α) : Tree.threshold K α ≤ L := by
  obtain ⟨hk,hl⟩ := h
  have hb : ((⌈α+4⌉₊:ℕ):ℝ) < α+5 := by
    linarith [Nat.ceil_lt_add_one (show 0≤α+4 by linarith)]
  have hj := Nat.cast_nonneg (α:=ℝ) j
  have hL : (100:ℝ)≤L := by linarith
  unfold Tree.threshold Permutation.start InitCapacity.factor
  refine max_le (by exact_mod_cast hL) (max_le hk (max_le ?_ ?_))
  · exact Nat.ceil_le.mpr (by linarith)
  · exact Nat.ceil_le.mpr (by linarith)

theorem descend (h : enough K L (j+1) α) : enough K L j (α+9) := by
  obtain ⟨hk,hl⟩ := h
  rw [Nat.cast_add,Nat.cast_one] at hl
  exact ⟨hk,by linarith⟩

def body (T : Machine) (L : ℕ) (α : ℝ) (X : Family) (m d : ℕ) :=
  circuit (insert L m d X) T L m d ⌈α+4⌉₊

def forward (T : Machine) (L : ℕ) : ℕ → ℝ → Family :=
  Nat.rec (motive:=fun _ => ℝ → Family) (fun _ n _ => Binary.callAt (L^2) n)
    fun _ recCall α m d => directed (body T L α (recCall (α+9)) m d) true

theorem base (h : enough K L 0 α) (ha : 0<α) (n v : ℕ) :
    accepts (forward T L 0 α n v) n v (gap α L) := by
  have hl := (max_le_iff.mp (here h ha)).1
  have hb := (Permutation.stages (max_le_iff.mp (here h ha)).2).2.1
  have h' : (α+1)*L ≤ ((L^2:ℕ):ℝ) := by
    apply le_trans _ (Permutation.clock (by norm_num : (0:ℝ)≤2) hb)
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil (α+4)]) (by positivity)
  refine weaken (F:=Binary.callAt (L^2) n) (Binary.action h' n v) ?_
  have e : tolerance α L ≤ gap α L := by
    unfold tolerance gap
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  exact (div_le_self (Real.exp_pos _).le (by norm_num : (1:ℝ)≤8)).trans e

theorem descendants (hm : m≤2^(j+1)) (hd : 1≤d)
    (h : ∀ {n v : ℕ}, n≤2^j → 1≤v → v≤n → accepts (X n v) n v δ) : supplied X m d δ := by
  intro n hn hnm
  apply h
  · rw [pow_succ] at hm
    omega
  · exact le_min hd (by omega)
  · exact min_le_right ..

end FourierSchur.RecursiveCompiler.Substitution

end
end
