import FourierSchur.Recursion.Twin
import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM
import FourierSchur.CircuitPrimitives.PermutationNetworkPair

-- Recursive Compiler Direct
section

/-! At the last inverse extension, every input path has at most r+d
rows. Both masks keep their positions. The residual pair keeps its two
tableaux, including their shape; only the permitted height changes. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct
open Model
open RowRecursionBoundary (Live res fit)
open RowRecursionChild (tag)
open AppendInsert (key before after copies_entry marked preGood postGood project_at
  preWidth postWidth after_support match_source join_left join_right join_width)
open Tail (blank badge)
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RectShift (front)
open RowCut (Words)
variable {M r d h v w n : ℕ} {t : ℝ}

def raised (h : ℕ) (i : Live M r d v) : RowRecursionChild.Live M r (d+h) v :=
  ⟨⟨i.val.2.1, i.val.2.2.1, InitHalving.jump (by omega) i.val.2.2.2⟩,i.property⟩

theorem absent (r d h : ℕ) (q : Inputs M (r+d) w) :
    key (r+d) (AppendPort.weaken r d h q) = blank q.1 := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext b i
  exact (AppendInsert.marked_zero ..).mpr
    ((RowHalving.row_weaken r d h q b i).trans_lt (CutRatioDelete.row_lt q.2.val b i))

theorem same_record (h : ℕ) (q : Inputs M (r+d) w) (z : HeckeSplit.Residual q.1.val r d) :
    CutInsert.Recorded (AppendPort.weaken r d h q).2.val
      (⟨z.1,InitHalving.jump (by omega) z.2⟩ : HeckeSplit.Residual q.1.val r (d+h))
      q.2.val z := by
  refine ⟨fun _ => id,RowHalving.upper_id r d h q,?_,?_⟩
  · intro b i
    cases b <;> rfl
  · intro b i hi
    exact ((RowHalving.row_weaken r d h q b i).trans_lt
      (CutRatioDelete.row_lt q.2.val b i) |>.not_ge hi).elim

theorem active (x : Domain M (r+d) w) (i : Live M r d v)
    (hi : preGood M w r d h v t (weak r d h x) i.val ≠ 0) :
    i.val.1 = blank i.val.2.1 ∧ AppendInsert.join r d h (raised h i).val i.val := by
  rw [preGood,project_at,if_pos i.property,CutLaw.act_apply] at hi
  obtain ⟨y,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨hy,hx⟩ := mul_ne_zero_iff.mp e
  change (∑ j, if y = AppendPort.weaken r d h j then RowHalving.amplitude x j else 0) ≠ 0 at hx
  obtain ⟨q,_,eq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have eq' : y = AppendPort.weaken r d h q := by
    by_contra hn
    exact eq (if_neg hn)
  subst y
  rcases i with ⟨⟨s,k,z⟩,hw⟩
  rw [before,copies_entry,RowHalving.restrict_weaken,absent] at hy
  have hs : s = blank q.1 := by
    by_contra hn
    exact hy (if_neg hn)
  subst s
  rw [if_pos rfl] at hy
  have hk : k = q.1 := by
    by_contra hn
    simp [CutLaw.boundedInput,Matrix.blockDiagonal'_apply_ne _ _ _ hn] at hy
  subst k
  refine ⟨rfl,(AppendPort.weaken r d h q).2.val,q.2.val,?_,same_record h q z⟩
  exact (absent r d h q).symm

theorem equal (ht : 1 < t) (x : Domain M (r+d) w)
    (i : Live M r d v) (j : RowRecursionChild.Live M r (d+h) v)
    (e : AppendInsert.join r d h j.val i.val) :
    postGood M w r d h v t (weak r d h x) j.val =
      preGood M w r d h v t (weak r d h x) i.val := by
  rw [preGood,postGood,project_at,project_at,if_pos i.property,if_pos j.property,
    match_source ht e]

theorem reindex (hd : 0<d) (ht : 1<t) (x : Domain M (r+d) w)
    (F : RowRecursionChild.Live M r (d+h) v → Space n) :
    ∑ j, postGood M w r d h v t (weak r d h x) j.val • F j =
      ∑ i : Live M r d v, preGood M w r d h v t (weak r d h x) i.val • F (raised h i) := by
  apply PiLp.ext
  intro z
  let E := PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Bits n => ℂ) z
  change E (∑ j, postGood M w r d h v t (weak r d h x) j.val • F j) =
    E (∑ i : Live M r d v, preGood M w r d h v t (weak r d h x) i.val • F (raised h i))
  rw [map_sum,map_sum]
  refine CutInsert.sum_match _ _ (fun j i => AppendInsert.join r d h j.val i.val)
    ?_ ?_ (fun _ _ _ p q => Subtype.ext (join_left p q))
    (fun _ _ _ p q => Subtype.ext (join_right p q)) ?_
  · intro j hj
    have e : postGood M w r d h v t (weak r d h x) j.val ≠ 0 := by
      intro g
      simp [g] at hj
    rw [postGood,project_at,if_pos j.property] at e
    obtain ⟨i,hi,_⟩ := after_support e
    exact ⟨⟨i,(join_width hd hi).symm.trans_le j.property⟩,hi⟩
  · intro i hi
    exact ⟨raised h i,(active (t:=t) x i (by intro g; simp [g] at hi)).2⟩
  · intro j i he
    rw [equal ht x i j he]
    by_cases hi : preGood M w r d h v t (weak r d h x) i.val = 0
    · simp [hi]
    have e : j = raised h i := Subtype.ext (join_right he (active x i hi).2)
    rw [e]

theorem child (hd : 0<d) (hc : 2 ≤ d+h) (ht : 1<t) (v : ℕ) (x : Domain M (r+d) w) :
    Tail.child hc 1 t v (weak r d h x) =
      ∑ i : Live M r d v, preGood M w r d h v t (weak r d h x) i.val •
        front (badge (raised h i)) (column hc 1 (RowRecursionChild.res (raised h i))) :=
  reindex hd ht x (fun i => front (badge i) (column hc 1 (RowRecursionChild.res i)))

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Tail Job
section

/-! The last two deformation calls use the original capacity even when
the output alphabet is larger than that capacity. The padding arithmetic
also defines a total binary program on malformed jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tail
open Model RowExtensionPrinter EffectiveLibraryBits
open InteractionLayerNext (Printed PortAction chain_length chain_printed)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (delta retained width Input)
open AppendInsert (Source parameter parameter_gt)
open RowCut (Words)
open RowExtension.Integrated (fields fields_fast)
open SmallUniform (nplus max_fast)
open EffectiveLibraryBinary (nat_sub)
variable {M r d h w v c L u s K : ℕ} {A B ε : ℝ}

def enlarge (M r c : ℕ) := max 1 (max M (r+c-M))
theorem fits (M r c : ℕ) : r+c ≤ 2*enlarge M r c := by unfold enlarge; omega
def height (z : ℕ) :=
  (fields z).2.2+(z.unpair.2.unpair.2.unpair.1-z.unpair.2.unpair.1.unpair.2)
def printer (T : ℕ → Body) (z : ℕ) :=
  let a := fields z
  suffix (le_max_left _ _) (fits a.1 a.2.1 (height z)) (execute T 2 z) (execute T 3 z)

theorem printed {T : ℕ → Body} (hT : Printed T) : Printed (printer T) := by
  let m := fun z => enlarge (fields z).1 (fields z).2.1 (height z)
  have h := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp h.fst).snd
  have s := (TMPair.unpair.comp h.snd).fst
  have su := nat_sub.comp (s.pair u)
  have ch := nplus fields_fast.snd.snd su
  have c : Fast height := ch
  have r := fields_fast.snd.fst
  have w := nplus r c
  have wm := nat_sub.comp (w.pair fields_fast.fst)
  have mf := max_fast (fast_const 1) (max_fast fields_fast.fst wm)
  have f : Fast m := mf
  have hm (z : ℕ) : 1 ≤ m z := le_max_left _ _
  have hs (z : ℕ) := fits (fields z).1 (fields z).2.1 (height z)
  have a := leave_printed (Stage.header_fast f) (InteractionLayerNext.Rows.execute_printed hT 2)
  have b := RowExtension.Integrated.binary f r c hm hs
  have g : Printed (fun z => undo (hm z) (hs z)) :=
    ⟨b.1,b.2.2,TMAdjoint.uniform_dagger b.2.2⟩
  have e := Erase.binary (Stage.pairSize_fast f) (RowHalvingPrint.pairBits_fast f w)
  exact chain_printed a (chain_printed g (chain_printed e (InteractionLayerNext.Rows.execute_printed hT 3)))

theorem cost (hm : 1 ≤ M) (hs : r+c ≤ 2*M) (a b : Body) :
    let q := suffix hm hs a b
    q.2.length+6*q.1 ≤ AppendRoute.fee M+(a.2.length+6*a.1)+(b.2.length+6*b.1) := by
  have f := (Stage.complete_price hm hs (Nat.zero_le M)).2
  have p := Erase.fee (Stage.pairSize M) (RowHalvingPrint.pairBits M (r+c))
  dsimp only [Erase.gate] at p
  have n : Stage.pairSize M+RowHalvingPrint.pairBits M (r+c) ≤ Stage.sepSize M r c :=
    Stage.sepIn M r c
  have h := Stage.sepOut M r c
  unfold Guard.size RowRecursionPrint.Heads.span at h
  have t : 1 ≤ RowRecursionPrint.Stage.allowance M := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  have z : AppendRoute.fee M = 15000000*RowRecursionPrint.Stage.allowance M :=
    Nat.mul_assoc _ _ _
  simp only [suffix,InteractionLayerNext.chain_length,leave_length]
  simp only [InteractionLayerNext.chain_width,z]
  dsimp only [leave,undo]
  rw [dagger_cost]
  omega

def site (M r c : ℕ) (a b : Body) :=
  suffix (le_max_left _ _) (fits M r c) a b

theorem site_ok (hm : 1 ≤ M) (hs : r+c ≤ 2*M) (a b : Body) :
    site M r c a b = suffix hm hs a b := by
  have e {m : ℕ} (h₁ : 1 ≤ m) (h₂ : r+c ≤ 2*m) (he : m=M) :
      suffix h₁ h₂ a b = suffix hm hs a b := by subst m; rfl
  have he : enlarge M r c = M := by unfold enlarge; omega
  exact e (le_max_left _ _) (fits M r c) he

theorem exact_job (x : Input L M u s w) (T : ℕ → Body) (K : ℕ) :
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
      (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
    let z := pack K L M u s w
    printer T z = suffix hm hs (execute T 2 z) (execute T 3 z) := by
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  let z := pack K L M u s w
  have a : fields z = (M,retained L u,2*delta L u) := by
    simp only [z,fields,InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  have b : height z = 2*delta L u+(s-u) := by
    simp only [height,z,fields,InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  have q : site (fields z).1 (fields z).2.1 (height z) (execute T 2 z) (execute T 3 z) =
      site M (retained L u) (2*delta L u+(s-u)) (execute T 2 z) (execute T 3 z) := by
    rw [a,b]
  exact q.trans (site_ok hm hs _ _)

def LastTwo (T : ℕ → Body) (x : Input L M u s w) (K : ℕ) (ε : ℝ) : Prop :=
  let r := retained L u
  let c := 2*delta L u+(s-u)
  let hc : 1 ≤ c := by have := (RowRecursionPrice.cut_ok x).2.1; unfold c; omega
  let t := parameter L (delta L u)
  let z := pack K L M u s w
  PortAction (execute T 2 z).2
    (InteractionLayerNext.Order.column (M:=M) (w:=width M u w) hc 1)
    (InteractionLayerNext.Order.column hc t) ε ∧
  PortAction (execute T 3 z).2
    (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ r+c by omega) t)
    (InteractionLayerNext.Order.column (show 1 ≤ r+c by omega) 1) ε

theorem two_calls (x : Input L M u s w) (T : ℕ → Body) (K : ℕ)
    (hM : (M:ℝ) ≤ Real.exp (B*L)) (hA : 840+5*B+A ≤ (L:ℝ))
    (he : 0 ≤ ε) (htwo : LastTwo T x K ε)
    (ψ : Words (Source M (retained L u) (2*delta L u) (s-u) w)) :
    let hc : 2 ≤ 2*delta L u+(s-u) := (by have := (RowRecursionPrice.cut_ok x).2.1; omega)
    let z := pack K L M u s w
    let q := printer T z
    q.2.length+6*q.1 ≤ AppendRoute.fee M+
      ((execute T 2 z).2.length+6*(execute T 2 z).1)+
      ((execute T 3 z).2.length+6*(execute T 3 z).1) ∧
    Maps q (child hc 1 (parameter L (delta L u)) (width M u w) ψ)
      (enlarged hc 1 ψ) ((2*ε+Real.exp (-A*L))*‖ψ‖) := by
  obtain ⟨_,hΔ,hu,hcut,_,_,_,_,_⟩ := RowRecursionPrice.cut_ok x
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) x.scale)
  have hc : 2 ≤ 2*delta L u+(s-u) := by omega
  have hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  have ht := parameter_gt hl hΔ
  have hp := RowRecursionChild.finish_error (r:=retained L u) hl hM hA hΔ (by omega) hs ψ
  dsimp only at hp
  rw [show CutWidth.cutoff M (retained L u+2*delta L u) w = width M u w by rw [hcut]; rfl] at hp
  dsimp only
  rw [exact_job x T K]
  exact ⟨cost hm hs _ _,suffix_action hm (by omega) hc hs ht he (width M u w) ψ _ _
    htwo.1 htwo.2 hp⟩

end FourierSchur.RecursiveCompiler.Tail

end
end

-- Recursive Compiler Explicit
section

/-! Three calls of the very same padded Fourier gate list. The middle
Hodge transform occurs only once. Both spectator offsets are explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit
open Model NandCompiler RectRegisters RectShift RectWalk
open SmallUniform (PacketBoth)
open SchurFront (variableWord)
open InteractionLayerNext (PortAction chain chain_action)
open InteractionLayerNext.Rows (directed)
variable {M N d v : ℕ} {ε δ G : ℝ} {F S C : Box}

def tag (N d v : ℕ) := W N+BitCircuit.width (RectCreate.Meta N d v)

def first (N d v : ℕ) (S : Box) : Box := leave (tag N d v) (directed S true)
def column (N d : ℕ) (S : Box) : Box := leave (A N d) S

theorem first_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (src (N:=N) (v:=v) hd) dst ε) :
    PortAction (first N d v S).2 initial (RectMiddle.full (N:=N) (v:=v) hd) ε := by
  have t := (h.symm.reindex top).carry he Item.tag
  simp only [Function.comp_apply,dst,top,top_dst,front_ket] at t
  exact t

theorem column_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (src (N:=N) (v:=v) hd) dst ε)
    (T : ∀ i : Item N d v, Tableaux.SYT i.r) :
    PortAction (column N d S).2 (fun i => columns hd i (T i)) (fun i => RectWalk.projected hd i (T i)) ε := by
  let e := fun q : Σ i : Item N d v, Keys i => branch q.1 (T q.1) q.2
  have g := (h.reindex e).carry he (fun q => variableWord hd q.1.l q.2.1)
  have t := g.superpose (Y:=Item N d v) (J:=Keys) (fun i a => ⟨i,a⟩) amp
  simp only [Function.comp_apply,e,RectWalk.expand] at t
  exact t

structure Parts where
  create : Box
  coset : Box
  hodge : Box
  replace : Box
  change : Box

def last (N d v : ℕ) (S R : Box) : Box :=
  chain (chain (leave (tag N d v) (column N d S)) R) (directed (column N d S) true)

def join (N d v : ℕ) (p : Parts) (S : Box) : Box :=
  chain (chain (chain p.create (first N d v S)) p.hodge) (last N d v S p.replace)

def core (N d v : ℕ) (p : Parts) (F : Box) : Box :=
  join N d v p (fj N d p.coset F)

def Replace (R : Box) (N d v : ℕ) (hd : 2≤d) :=
  PortAction R.2 (fun i : Item N d v => front i.tag (RectWalk.projected hd i i.L.C))
    (fun i => RectWalk.projected hd i i.Q) 0

theorem last_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (src (N:=N) (v:=v) hd) dst ε) {R : Box} (r : Replace R N d v hd) :
    PortAction (last N d v S R).2 (RectMiddle.lower (N:=N) (v:=v) hd) (fun i => i.final hd)
      (ε+ε) := by
  have a := (column_run (S:=S) hd he h (fun i => i.L.C)).carry he Item.tag
  have b := (column_run (S:=S) hd he h (fun i => i.Q)).symm
  have t := chain_action (c:=chain (leave (tag N d v) (column N d S)) R)
    (c':=directed (column N d S) true)
    (chain_action (c:=leave (tag N d v) (column N d S)) (c':=R) a r) b
  rw [add_zero] at t
  exact t

structure Ready (p : Parts) (N d v : ℕ) (hd : 2≤d) (δ : ℝ) : Prop where
  create : PortAction p.create.2 (fun i : Item N d v => ket i.input) initial 0
  coset : Wiring p.coset N d v hd δ
  hodge : PortAction p.hodge.2 (RectMiddle.full (N:=N) (v:=v) hd) (RectMiddle.lower hd) δ
  replace : Replace p.replace N d v hd

theorem core_run (hd : 2≤d) (he : 0≤δ) {p : Parts} (h : Ready p N d v hd δ)
    (hw : W N≤F.1) (hf : PacketBoth hw F.2 G δ) :
    PortAction (core N d v p F).2 (fun i : Item N d v => ket i.input) (fun i => i.final hd) (7*δ) := by
  let S := fj N d p.coset F
  have y := fj_action (F:=F) (C:=p.coset) hd he hw hf h.coset
  have a := chain_action (c:=p.create) (c':=first N d v S) h.create
    (first_run (S:=S) hd (add_nonneg he he) y)
  have b := chain_action (c:=chain p.create (first N d v S)) (c':=p.hodge) a h.hodge
  have e := chain_action (c:=chain (chain p.create (first N d v S)) p.hodge)
    (c':=last N d v S p.replace) b
    (last_run (S:=S) (R:=p.replace) hd (add_nonneg he he) y h.replace)
  rw [show 0+(δ+δ)+δ+(δ+δ+(δ+δ)) = 7*δ by ring] at e
  exact e

theorem raw (hd : 2≤d) (hv : 1≤v) (he : 0≤δ) {p : Parts} (h : Ready p (d*v) d v hd δ)
    (hw : W (d*v)≤F.1) (hf : PacketBoth hw F.2 G δ) :
    PortAction (core (d*v) d v p F).2
      (fun q : RectEncoder.Label (d*v) d v => ket (RectEncoder.input q))
      (RectEncoder.output (by omega)) (7*δ) := by
  choose i h₁ h₂ using RectEncoder.complete (N:=d*v) rfl (by omega : 1≤d) hv
  have e := (core_run (F:=F) hd he h hw hf).reindex i
  simp only [Function.comp_def,h₁,← RectOne.final_eq hd,h₂] at e
  exact e

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Direct Port
section

/-! The exact insertion in the terminal case between the small and
recursive rectangular registers. The two child contracts use the actual
FourierCode input and the ordered two-word output. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct
open Model
open InteractionLayerNext (PortAction chain chain_action)
open InteractionLayerNext.Order (output output_label)
open RowExtensionPrinter.Stage (header tagPos)
open RowRecursionBoundary (Live res fit)
open AppendInsert (preGood Source)
open Tail (badge blank Body)
open InitLaunch (Domain)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open NandCompiler (ket join)
open SchurSlice (W)
variable {M r d h v w c : ℕ} {t δ ε : ℝ} {E F : Body}

def right (h : ℕ) (i : Live M r d v) : RectEncoder.Label (RowRecursionChild.cap M (d+h) v) (d+h) v :=
  AppendPort.label (RowRecursionChild.fit (RowRecursionChild.res (raised h i)) (RowRecursionChild.bound _))
def left (i : Live M r d v) : RectEncoder.Label (d*v) d v :=
  AppendPort.label (fit (res i))

def raw (hc : 2 ≤ d+h) (i : Live M r d v) :=
  front (badge (raised h i)) (column hc 1 (RowRecursionChild.res (raised h i)))
def final (hd : 2 ≤ d) (i : Live M r d v) :=
  front (badge (raised 0 i)) (column hd 1 (fit (res i)))

theorem blank_egress (hd : 2 ≤ d) (t : ℝ) (v : ℕ) (x : Domain M (r+d) w) :
    narrow hd 1 t v (weak r d h x) =
      ∑ i : Live M r d v, preGood M w r d h v t (weak r d h x) i.val • final hd i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : preGood M w r d h v t (weak r d h x) i.val = 0
  · rw [he,zero_smul,zero_smul]
  · rw [tags,(active x i he).1]
    rfl

def shrink (hm : 1 ≤ M) (c v : ℕ) : Body :=
  ⟨Resize.bank (header M) M (RowRecursionChild.cap M c v) c,Resize.circuit (tagPos hm) M (RowRecursionChild.cap M c v) c⟩

theorem shrink_one (hm : 1 ≤ M) (hc : 2 ≤ d+h) (i : Live M r d v) :
    run (shrink hm (d+h) v).2
      (ReachPad (Resize.left (header M) M (RowRecursionChild.cap M (d+h) v) (d+h)) (raw hc i)) =
      ReachPad (Resize.right (header M) M (RowRecursionChild.cap M (d+h) v) (d+h))
        (front (badge (raised h i)) (output (by omega) (right h i))) := by
  rw [right,output_label,← order_eq hc]
  have l : header M + RowHalvingPrint.pairBits M (d+h) ≤
      Resize.bank (header M) M (RowRecursionChild.cap M (d+h) v) (d+h) := Resize.left _ _ _ _
  have u : header M + RowHalvingPrint.pairBits (RowRecursionChild.cap M (d+h) v) (d+h) ≤
      Resize.bank (header M) M (RowRecursionChild.cap M (d+h) v) (d+h) := Resize.right _ _ _ _
  change run (Resize.circuit (tagPos hm) M (RowRecursionChild.cap M (d+h) v) (d+h))
      (ReachPad l (raw hc i)) =
    ReachPad u (front (badge (raised h i)) (column hc 1
      (RowRecursionChild.fit (RowRecursionChild.res (raised h i)) (RowRecursionChild.bound _))))
  simp only [raw,column,front_sum,front_smul,front_ket,map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with ⟨x,y⟩
  erw [encoded,encoded]
  let j := raised h i
  let q := RowRecursionChild.res j
  exact congrArg (fun u => HeckeFactor.encode q.1.val (d+h) 1 (x,y) q.2.val • u)
    (Resize.action (tagPos hm) hc (Nat.le_of_lt_succ q.1.isLt) (RowRecursionChild.bound j)
      (badge j) x y)

def marks (hm : 1 ≤ M) (d c n : ℕ) : Body :=
  onHead (header M) n ⟨Mark.room M,Mark.circuit hm c d⟩

theorem remap (hm : 1 ≤ M) (hs : r+(d+h) ≤ 2*M) (i : Live M r d v) :
    run (Mark.circuit hm (d+h) d) (ReachPad (Mark.small M) (ket (badge (raised h i)))) =
      ReachPad (Mark.small M) (ket (badge (raised 0 i))) := by
  let a := RowRecursion.lowerClock (blank i.val.2.1)
  let l : Bits (RowExtensionPrinter.Stage.size M) :=
    BitCircuit.code ((a.1,LabelConversion.Packed.mk a.2.1),LabelConversion.Packed.mk a.2.2)
  have e := Mark.action (c:=d) hm l i.val.2.1 i.val.2.2.1.2.1 i.val.2.2.1.2.2 hs (by omega)
  simp only [badge,label,HodgeLift.code_prod]
  simp only [Mark.source,l,HodgeLift.code_prod] at e
  exact e

def frames (ha : 1 ≤ c) (hb : 1 ≤ d) : Body := ⟨Frames.room c d,Frames.circuit ha hb⟩
theorem rows (h : ℕ) (i : Live M r d v) (ha : 1 ≤ RowRecursionChild.cap M (d+h) v) (hb : 1 ≤ d*v) :
    run (Frames.circuit ha hb) (ReachPad (Frames.source _ _) (ket (RectEncoder.input (right h i)))) =
      ReachPad (Frames.target _ _) (ket (RectEncoder.input (left i))) :=
  Frames.action ha hb (RowRecursionChild.bound (raised h i))
    (Nat.le_of_lt_succ (fit (res i)).1.isLt) (FourierCode.coords (left i).val.2)

def steps (hm : 1 ≤ M) (d c v : ℕ) (ha : 1 ≤ RowRecursionChild.cap M c v) (hb : 1 ≤ d*v)
    (E F : Body) : Body :=
  chain (shrink hm c v) (chain (leave (header M) (InteractionLayerNext.Rows.directed E true))
    (chain (marks hm d c (W (RowRecursionChild.cap M c v))) (chain (leave (header M) (frames ha hb))
      (leave (header M) F))))

theorem port (hm : 1 ≤ M) (hs : r+(d+h) ≤ 2*M) (hd : 2 ≤ d) (hc : 2 ≤ d+h)
    (ha : 1 ≤ RowRecursionChild.cap M (d+h) v) (hb : 1 ≤ d*v) (he : 0 ≤ ε) (hg : 0 ≤ δ)
    (hE : Enc E (RowRecursionChild.cap M (d+h) v) (d+h) v (by omega) ε)
    (hF : Enc F (d*v) d v (by omega) δ) :
    PortAction (steps hm d (d+h) v ha hb E F).2
      (raw (M:=M) (r:=r) (v:=v) hc) (final hd) (ε+δ) := by
  let A := fun i : Live M r d v => badge (raised h i)
  let B := fun i : Live M r d v => badge (raised 0 i)
  let a := fun i : Live M r d v => ket (RectEncoder.input (right h i))
  let b := fun i : Live M r d v => ket (RectEncoder.input (left i))
  have t₀ : PortAction (shrink hm (d+h) v).2 (raw hc)
      (fun i => front (A i) (output (by omega) (right h i))) 0 :=
    PortAction.of_exact (Resize.left _ _ _ _) (Resize.right _ _ _ _) (shrink_one hm hc)
  unfold Enc at hE
  have t₁ : PortAction (leave (header M) (InteractionLayerNext.Rows.directed E true)).2
      (fun i => front (A i) (output (by omega) (right h i))) (fun i => front (A i) (a i)) ε :=
    (hE.symm.reindex (right h)).carry he A
  let m := marks hm d (d+h) (W (RowRecursionChild.cap M (d+h) v))
  have t₂ : PortAction m.2 (fun i => front (A i) (a i)) (fun i => front (B i) (a i)) 0 :=
    PortAction.of_exact (onHead_fits _ _ _) (onHead_fits _ _ _)
      (fun i => onHead_run (q:=⟨_,Mark.circuit hm (d+h) d⟩) (Mark.small M) (remap hm hs i) (a i))
  have tf : PortAction (frames ha hb).2 a b 0 :=
    PortAction.of_exact (Frames.source _ _) (Frames.target _ _) (fun i => rows h i ha hb)
  have t₃ := tf.carry le_rfl B
  have t₄ : PortAction (leave (header M) F).2 (fun i => front (B i) (b i)) (final hd) δ := by
    unfold Enc at hF
    have hf := (hF.reindex left).carry hg B
    simp only [Function.comp_def,left,output_label] at hf
    unfold final
    simp only [order_eq]
    exact hf
  have e := chain_action (c:=shrink hm (d+h) v)
    (c':=chain (leave (header M) (InteractionLayerNext.Rows.directed E true))
      (chain m (chain (leave (header M) (frames ha hb)) (leave (header M) F)))) t₀
    (chain_action (c:=leave (header M) (InteractionLayerNext.Rows.directed E true))
      (c':=chain m (chain (leave (header M) (frames ha hb)) (leave (header M) F))) t₁
      (chain_action (c:=m) (c':=chain (leave (header M) (frames ha hb)) (leave (header M) F)) t₂
        (chain_action (c:=leave (header M) (frames ha hb)) (c':=leave (header M) F) t₃ t₄)))
  simp only [zero_add] at e
  exact e

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Return
section

/-! The inverse of the last two installed calls receives the actual
output of the halving loop. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tail
open Model
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (directed)
open RowRecursionPrice (delta width retained)
open RowHalvingScale (base)
open RowHalving (amplitude)
open PermutationNetwork (job)
open InitLaunch (Domain)
variable {L M r d h u w : ℕ} {A B ε : ℝ}

theorem terminal_entry (hd : 2 ≤ d) (x : Domain M (r+d) w) (h : ℕ) :
    enlarged (show 2 ≤ d+h by omega) 1 (weak r d h x) =
    RowHalvingPrint.state (show 2 ≤ r+(d+h) by omega) (by omega) 1 x := by
  have e := weak_grouped h x
    (column (show 2 ≤ r+(d+h) by omega) 1)
  refine e.trans ?_
  rw [← InteractionLayerNext.Order.half_eq,← RowHalving.extended (by omega : 2 ≤ r+d)]
  simp only [map_sum,map_smul,order_eq,InteractionLayerNext.Order.output_eq,
    InteractionLayerNext.Order.output_label]
  rfl

def beginInverse (T : ℕ → Body) (z : ℕ) : Body := directed (printer T (request z)) true

theorem beginInverse_printed {T : ℕ → Body} (hT : Printed T) : Printed (beginInverse T) := by
  have h := printed hT
  have g := SmallUniform.uniform_reindex h.2.2 request_fast
  exact ⟨h.1.comp request_fast,g,TMAdjoint.uniform_dagger g⟩

theorem from_loop (x : RowHalvingScale.Input L M u w) (T : ℕ → Body)
    (hM : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hA : 840+5*B+A ≤ (L:ℝ))
    (he : 0 ≤ ε) (htwo : LastTwo T (RowHalvingScale.extension x) (L^2) ε)
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let hc : 2 ≤ 2*delta L u+(base L u-u) := by omega
    let t := AppendInsert.parameter L (delta L u)
    let c := beginInverse T (job L M u w a i)
    let ψ := weak (retained L u) (2*delta L u) (base L u-u) y
    Maps c (RowHalvingPrint.state
      (show 2 ≤ retained L u+(2*delta L u+(base L u-u)) by omega) (by omega) 1 y)
      (child hc 1 t (width M u w) ψ) (2*ε+Real.exp (-A*L)) := by
  intro hd hc t c ψ
  obtain ⟨_,p⟩ := two_calls (RowHalvingScale.extension x) T (L^2)
    (RowHalvingScale.terminal_scale x hM).1 hA he htwo ψ
  have hm := (RowRecursionPrice.scale (RowHalvingScale.extension x)).2.2.2
  have hn := (RowHalvingScale.cut x).1.trans_le (x.site.trans (by omega : M ≤ 2*M))
  have hψ : ‖ψ‖ = 1 := weak_norm hm hd hn _ y
  rw [hψ,mul_one] at p
  unfold ψ at p
  rw [terminal_entry hd] at p
  unfold c beginInverse
  rw [request_eq]
  exact p.reverse

end FourierSchur.RecursiveCompiler.Tail

end
end

-- Recursive Compiler Build
section

/-! Ordinary pieces at every rectangle size. Unused ancillas are
removed before composing the three Fourier invocations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit
open Model NandCompiler RectRegisters RectShift
open InteractionLayerNext (PortAction chain chain_action)
open RowRecursionBoundary (fit price)
open CutWidthProjection (Inputs)
open SmallUniform (PacketBoth)
variable {X : Type} {n m M N d v k : ℕ} {δ g : ℝ}
    {x : X → Space n} {y : X → Space m}

theorem shorten (h : Routed x y g δ) :
    ∃ p : Box, Link p x y δ ∧ (p.2.length : ℝ) ≤ g ∧ p.1 ≤ max n m+2*p.2.length := by
  obtain ⟨N,a,b,c,hc,hx⟩ := h
  have z := max_le a b
  obtain ⟨l,hl,_,e,he,hcover⟩ := PulseSlot.Visit.directory z c
  obtain ⟨q,hq⟩ := PulseSlot.Visit.trim hcover
  have ha := le_max_left n m
  have hb := le_max_right n m
  have hk := Nat.le_add_right (max n m) l
  refine ⟨⟨_,q⟩,⟨ha.trans hk,hb.trans hk,?_⟩,?_,?_⟩
  · intro i
    have t := hq.defect_norm he (ReachPad ha (x i)) (ReachPad hb (y i))
    rw [← ReachPad_add,PulseCompact.defect] at t
    simp only [ReachPad_comp] at t
    exact t.trans_le (hx i)
  · exact (congrArg (fun l : ℕ => (l:ℝ)) hq.size.symm).trans_le hc
  · exact Nat.add_le_add_left (hl.trans_eq (congrArg (2*·) hq.size)) _

def limit (a b k : ℕ) := k + 6*(max a b+2*k)
def bill (C : Box) := C.2.length+6*C.1

theorem paid {C : Box} (h : (C.2.length:ℝ) ≤ k) (e : C.1 ≤ max n m+2*C.2.length) :
    bill C ≤ limit n m k := by
  have hz : C.2.length ≤ k := Nat.cast_le.mp h
  unfold bill limit
  omega

theorem gates (h : Move x y k δ) :
    ∃ C : Box, PortAction C.2 x y δ ∧ bill C ≤ limit n m k := by
  obtain ⟨C,hc,hl,hw⟩ := Supplier.trim h
  exact ⟨C,hc,paid (C:=C) hl hw⟩

def prepareBill (N d v : ℕ) :=
  limit (W N) (tag N d v+B N d) (RectCreate.fee N d v)
def cosetBill (N d : ℕ) (δ : ℝ) := limit (A N d) (B N d) (SchurFront.wiringBudget N d δ)
def middleBill (N d v : ℕ) (δ : ℝ) :=
  limit (tag N d v+A N d) (tag N d v+(A N d+A N d))
    (RectMiddle.firstBill N d v+HodgeCircuit.cost N d v δ+RectMiddle.lastBill N d v)
def replaceBill (N d v : ℕ) :=
  limit (tag N d v+(A N d+B N d)) (A N d+B N d) (RectReplace.budget N)
def changeBill (M d v : ℕ) := limit (A (d*v) d+A (d*v) d)
  (InteractionLayerNext.Order.pairSize M d) (price M (d*v) d+Supplier.fee M d)

structure Paid (p : Parts) (M d v : ℕ) (δ : ℝ) : Prop where
  create : bill p.create ≤ prepareBill (d*v) d v
  coset : bill p.coset ≤ cosetBill (d*v) d δ
  hodge : bill p.hodge ≤ middleBill (d*v) d v δ
  replace : bill p.replace ≤ replaceBill (d*v) d v
  change : bill p.change ≤ changeBill M d v

def Output (C : Box) (M d v : ℕ) (hd : 1≤d) :=
  PortAction C.2 (fun q : Inputs M d v => RectEncoder.output hd (AppendPort.label (fit q)))
    (fun q => InteractionLayerNext.Order.output hd (AppendPort.label q)) 0

theorem change (hm : 1≤M) (hd : 1≤d) (v : ℕ) :
    ∃ C, Output C M d v hd ∧ bill C ≤ changeBill M d v := by
  have h := (RowRecursionBoundary.columns M v hd 1).symm.trans
    ((Hodge.ordered hm hd v).reindex AppendPort.label)
  rw [zero_add,← Nat.cast_add] at h
  exact gates h

theorem build (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (hδ : 0<δ) (hδ' : δ ≤ 1/10) :
    ∃ p : Parts, Ready p (d*v) d v hd δ ∧ Output p.change M d v (by omega) ∧ Paid p M d v δ := by
  have hn : 2 ≤ d*v := hd.trans (Nat.le_mul_of_pos_right d hv)
  obtain ⟨a,ha,ka⟩ := gates (exact_move (RectCreate.reach (N:=d*v) rfl hd hv))
  obtain ⟨b,hb,kb,wb⟩ := shorten (RectFJ.coset hn hd hδ hδ' v)
  have m := RectMiddle.implement hd hδ.le (HodgeCircuit.implement (d*v) d v rfl hd hv δ hδ hδ')
  rw [← Nat.cast_add,← Nat.cast_add] at m
  obtain ⟨c,hc,kc⟩ := gates m
  obtain ⟨r,hr,kr⟩ := gates (RectWalk.replace hd (RectReplace.physical (N:=d*v) rfl hd hv))
  obtain ⟨o,ho,ko⟩ := change hm (by omega : 1≤d) v
  exact ⟨⟨a,b,c,r,o⟩,⟨ha,hb,hc,hr⟩,ho,⟨ka,paid (C:=b) kb wb,kc,kr,ko⟩⟩

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Combined
section

/-! The T calls used by the two actual pieces of the extension are the
four listed calls of the ordered supplier, with no additional calls for
the adjoints or for changing coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model QueryPhysical
open InteractionLayerNext (Installed Printed chain chain_length chain_printed)
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowCut (Words)
open RowHalvingScale (base)
open PermutationNetwork (job)
open InitLaunch (Domain)
variable {V T U : Machine} {M u s w L K t e G R N : ℕ} {A B η δ : ℝ} {lib : Library}

def amount (q : Cell) : ℕ := q.2.length+6*q.1
theorem amount_chain (p q : Cell) : amount (chain p q) ≤ amount p+amount q := by
  rw [amount,chain_length,InteractionLayerNext.chain_width,amount,amount]
  omega

theorem physical (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ)
    (hm' : (M:ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (ψ : Words (Labels L M u s w)) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowRecursionPrice.cut_ok x).2.1; omega)
    let hc : 2 ≤ 2*delta L u+(s-u) := by omega
    let θ := AppendInsert.parameter L (delta L u)
    let z := pack N L M u s w
    let ε := 3*tolerance A L*‖ψ‖
    Printed (binaryPass T) ∧ Printed (Tail.printer T) ∧
    amount (binaryPass T z) + amount (Tail.printer T z) ≤
      2*AppendRoute.fee M + 4*(M*N^e)*(1+R) + 24*(M*N^e) ∧
    Maps (binaryPass T z) (entry hd 1 ψ) (narrow hd 1 θ (width M u w) ψ) ε ∧
    Maps (Tail.printer T z) (Tail.child hc 1 θ (width M u w) ψ) (Tail.enlarged hc 1 ψ) ε := by
  obtain ⟨⟨p,q,r,f⟩,hb⟩ := Calls.installed ht hT hn x ha hA hm hs hg hi
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  obtain ⟨c₁,a₁⟩ := two_calls x T N hm' hL he ⟨p,q⟩ ψ
  obtain ⟨c₂,a₂⟩ := Tail.two_calls x T N hm' hL he ⟨r,f⟩ ψ
  have e' : 2*tolerance A L + Real.exp (-(A+1)*L) = 3*tolerance A L := by
    unfold tolerance
    ring
  rw [e'] at a₁ a₂
  refine ⟨binaryPass_printed ht,Tail.printed ht,?_,a₁,a₂⟩
  unfold amount
  unfold Calls.price at hb
  omega

def roll (T U : Machine) (z : ℕ) :=
  chain (Tail.beginInverse T z) (chain (U z) (recover T z))

theorem roll_printed (ht : Printed T) (hu : Printed U) : Printed (roll T U) :=
  chain_printed (Tail.beginInverse_printed ht) (chain_printed hu (recover_printed ht))

/-- The middle machine includes both rectangular boundaries and the
path insertion. Its error is recorded separately. -/
theorem roll_action (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Installed V lib (L^2) M (base L u+w) G R δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let hc : 2 ≤ 2*delta L u+(base L u-u) := by omega
    let θ := AppendInsert.parameter L (delta L u)
    let ψ := weak (retained L u) (2*delta L u) (base L u-u) y
    let z := job L M u w a i
    Maps (U z) (Tail.child hc 1 θ (width M u w) ψ) (narrow hd 1 θ (width M u w) ψ) η →
    Maps (roll T U z)
      (RowHalvingPrint.state
        (show 2 ≤ retained L u+(2*delta L u+(base L u-u)) by omega) (by omega) 1 y)
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + η) := by
  obtain ⟨⟨p,q,r,f⟩,_⟩ := Calls.installed ht hT hn (RowHalvingScale.extension x) ha hA hm hs hg hi
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have h₁ := Tail.from_loop x T hm' hL he ⟨r,f⟩ a i y
  have h₂ := (recover_permutation x T hm' hL he ⟨p,q⟩ a i y).2
  intro hd hc θ ψ z h
  exact (h₁.seq (h.seq h₂)).weaken (by simp only [tolerance,neg_mul]; exact le_of_eq (by ring))

theorem reverse_amount (p : Cell) : amount (InteractionLayerNext.Rows.directed p true) = amount p := by
  simp only [amount,InteractionLayerNext.Rows.directed,if_true,dagger_cost]

theorem roll_amount (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Installed V lib (L^2) M (base L u+w) G R δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (U : Machine) (a i : ℕ) :
    let z := job L M u w a i
    amount (roll T U z) ≤ amount (U z) + 2*AppendRoute.fee M +
      4*(M*(L^2)^e)*(1+R) + 24*(M*(L^2)^e) +
      (81+15*(RowExtensionPrinter.Stage.pairSize M + RowHalvingPrint.pairBits M u)) := by
  have price := (physical ht hT hn (RowHalvingScale.extension x) ha hA hm hs hg hi
    (RowHalvingScale.terminal_scale x hm').1 hL 0).2.2.1
  intro z
  refine (amount_chain _ _).trans ((Nat.add_le_add_left (amount_chain _ _) _).trans ?_)
  unfold z
  rw [recover_eq,Tail.beginInverse,terminalPass,request_eq,reverse_amount]
  have hh := amount_chain (InteractionLayerNext.Rows.directed
    (binaryPass T (pack (L^2) L M u (base L u) w)) true)
    (Erase.gate (RowExtensionPrinter.Stage.pairSize M)
      (RowHalvingPrint.pairBits M (retained L u+2*delta L u)))
  rw [reverse_amount] at hh
  have cost : amount (Erase.gate (RowExtensionPrinter.Stage.pairSize M)
      (RowHalvingPrint.pairBits M (retained L u+2*delta L u))) ≤
      81+15*(RowExtensionPrinter.Stage.pairSize M+RowHalvingPrint.pairBits M u) := by
    rw [(RowHalvingScale.cut x).1]
    exact Erase.fee _ _
  omega

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Direct Print
section

/-! The terminal job supplies all dimensions to the same binary printer;
malformed requests also have a defined output, with positive capacities. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct
open Model SmallUniform EffectiveLibraryBits
open RowExtensionPrinter.Stage (header_fast tagPos header)
open InteractionLayerNext (Printed chain_printed)
open RowExtension.Integrated (fields fields_fast)
open RowRecursionPrice (delta width)
open RowHalvingScale (base)
open PermutationNetwork (job)
open Tail (Body)
open EffectiveLibraryBinary (nat_sub)
open SchurSlice (W)

section
variable {M D C V : ℕ → ℕ} {E F : ℕ → Body}
theorem printed (m : Fast M) (d : Fast D) (c : Fast C) (v : Fast V)
    (hm : ∀ q, 1 ≤ M q) (ha : ∀ q, 1 ≤ RowRecursionChild.cap (M q) (C q) (V q))
    (hb : ∀ q, 1 ≤ D q*V q) (he : Printed E) (hf : Printed F) :
    Printed (fun q => steps (hm q) (D q) (C q) (V q) (ha q) (hb q) (E q) (F q)) := by
  have a : Fast (fun q => RowRecursionChild.cap (M q) (C q) (V q)) :=
    RowExtensionPrinter.Stage.clip m (nprod c v)
  have b := nprod d v
  have p := header_fast m
  have hw := Resize.print p m a c (fun q => tagPos (hm q))
  have hw' : Printed (fun q => shrink (hm q) (C q) (V q)) :=
    ⟨Resize.bank_fast p m a c,hw,TMAdjoint.uniform_dagger hw⟩
  have h₁ : Printed (fun q => InteractionLayerNext.Rows.directed (E q) true) :=
    ⟨he.1,he.2.2,TMAdjoint.uniform_dagger he.2.2⟩
  have h₂ : Printed (fun q => ⟨Mark.room (M q),Mark.circuit (hm q) (C q) (D q)⟩) := by
    have h := Mark.circuit_print m c d hm
    exact ⟨Mark.room_fast m,h,TMAdjoint.uniform_dagger h⟩
  have h₃ : Printed (fun q => frames (ha q) (hb q)) := by
    have h := Frames.print a b ha hb
    exact ⟨Frames.room_fast a b,h,TMAdjoint.uniform_dagger h⟩
  exact chain_printed hw' (chain_printed (leave_printed p h₁)
    (chain_printed (onHead_printed p (recordSize_fast.comp a) h₂)
      (chain_printed (leave_printed p h₃) (leave_printed p hf))))

theorem guard_pos (n : ℕ) : 0 < max 1 n := Nat.le_max_left 1 n

theorem height_fast : Fast Tail.height := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have su := nat_sub.comp (sw.fst.pair u)
  have h := nplus fields_fast.snd.snd su
  exact h

def select (M d c v : ℕ) (E F : Body) :=
  steps (M:=max 1 M) (le_max_left _ _) (max 1 d) (max 1 c) (max 1 v)
    (le_min (le_max_left _ _) (Nat.mul_pos (guard_pos _) (guard_pos _)))
    (Nat.mul_pos (guard_pos _) (guard_pos _)) E F

theorem select_printed (m : Fast M) (d : Fast D) (c : Fast C) (v : Fast V)
    (he : Printed E) (hf : Printed F) :
    Printed (fun q => select (M q) (D q) (C q) (V q) (E q) (F q)) := by
  have o := fast_const (α:=ℕ) (1:ℕ)
  exact printed (max_fast o m) (max_fast o d) (max_fast o c) (max_fast o v)
    (fun _ => le_max_left _ _)
    (fun _ => le_min (le_max_left _ _) (Nat.mul_pos (guard_pos _) (guard_pos _)))
    (fun _ => Nat.mul_pos (guard_pos _) (guard_pos _)) he hf

def requested (z : ℕ) :=
  width (fields z).1 z.unpair.2.unpair.1.unpair.2 z.unpair.2.unpair.2.unpair.2

def middle (E F : ℕ → Body) (x : ℕ) :=
  let z := request x
  select (fields z).1 (fields z).2.2 (Tail.height z) (requested z) (E x) (F x)

theorem middle_printed (he : Printed E) (hf : Printed F) : Printed (middle E F) := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have c := height_fast
  have v : Fast requested := RowHalvingPrint.width_fast fields_fast.fst u sw.snd
  exact select_printed (fields_fast.fst.comp request_fast) (fields_fast.snd.snd.comp request_fast)
    (c.comp request_fast) (v.comp request_fast) he hf
end

theorem select_eq {M d c v : ℕ} (hm : 1≤M) (hd : 1≤d) (hc : 1≤c) (hv : 1≤v) (E F : Body) :
    select M d c v E F = steps hm d c v (le_min hm (Nat.mul_pos hc hv)) (Nat.mul_pos hd hv) E F := by
  have e (m l k w : ℕ) (h₁ : 1 ≤ m) (h₂ : 1 ≤ RowRecursionChild.cap m k w) (h₃ : 1 ≤ l*w)
      (em : m=M) (ed : l=d) (ec : k=c) (ev : w=v) :
      steps h₁ l k w h₂ h₃ E F =
      steps hm d c v (le_min hm (Nat.mul_pos hc hv)) (Nat.mul_pos hd hv) E F := by
    subst m l k w
    rfl
  apply e (max 1 M) (max 1 d) (max 1 c) (max 1 v) (le_max_left _ _)
    (le_min (le_max_left _ _) (Nat.mul_pos (guard_pos _) (guard_pos _)))
    (Nat.mul_pos (guard_pos _) (guard_pos _)) (max_eq_right hm) (max_eq_right hd)
    (max_eq_right hc) (max_eq_right hv)

theorem middle_eq {L M u w : ℕ} (x : RowHalvingScale.Input L M u w) (E F : ℕ → Body) (a i : ℕ) :
    let hm := (RowRecursionPrice.scale (RowHalvingScale.extension x)).2.2.2
    let hd : 1 ≤ 2*delta L u := (by have := (RowRecursionPrice.cut_ok (RowHalvingScale.extension x)).2.1; omega)
    let hc : 1 ≤ 2*delta L u+(base L u-u) := by omega
    let hv := (RowRecursionPrice.width_ok (RowHalvingScale.extension x)).1
    let z := job L M u w a i
    middle E F z = steps hm (2*delta L u) (2*delta L u+(base L u-u)) (width M u w)
      (le_min hm (Nat.mul_pos hc hv)) (Nat.mul_pos hd hv) (E z) (F z) := by
  intro hm hd hc hv z
  unfold middle z
  rw [request_eq]
  simp only [Tail.height,requested,fields,InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  exact select_eq hm hd hc hv _ _

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Assemble
section

/-! The full encoder with the same Fourier device on the three branches. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit
open Model NandCompiler RectRegisters
open InteractionLayerNext (PortAction chain chain_action)
open RowRecursionBoundary (fit path)
open CutWidthProjection (Inputs)
open SmallUniform (PacketBoth)
variable {M N d v : ℕ} {δ g : ℝ} {F : Box} {p : Parts}

def front (hm : 1≤M) (hn : 1≤N) : Box :=
  ⟨Frames.room M N,Frames.circuit hm hn⟩

def circuit (hm : 1≤M) (hn : 1≤d*v) (p : Parts) (F : Box) : Box :=
  chain (chain (front hm hn) (core (d*v) d v p F)) p.change

theorem front_run (hm : 1≤M) (hn : 1≤d*v) :
    PortAction (front hm hn).2 (Hodge.input (M:=M) (d:=d) (v:=v))
      (fun q => ket (path q)) 0 :=
  PortAction.of_exact (Frames.source M (d*v)) (Frames.target M (d*v))
    (Hodge.fit_frame hm hn)

theorem circuit_enc (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hn : 1≤d*v)
    (hδ : 0≤δ) (h : Ready p (d*v) d v hd δ) (he : Output p.change M d v (by omega))
    (hw : W (d*v)≤F.1) (hf : PacketBoth hw F.2 g δ) :
    Enc (circuit hm hn p F) M d v (by omega) (7*δ) := by
  have a := (raw (F:=F) hd hv hδ h hw hf).reindex (fun q : Inputs M d v => AppendPort.label (fit q))
  have b := chain_action (c:=front hm hn) (c':=core (d*v) d v p F)
    (front_run hm hn) a
  have e := chain_action (c:=chain (front hm hn) (core (d*v) d v p F))
    (c':=p.change) b he
  have eq : (fun q : Inputs M d v => InteractionLayerNext.Order.output (by omega : 1≤d) (AppendPort.label q)) =
      InteractionLayerNext.Order.column (by omega : 1≤d) 1 :=
    funext (InteractionLayerNext.Order.output_label _)
  rw [zero_add,add_zero,eq] at e
  exact Enc.of_inputs e

theorem exists_parts (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hδ : 0<δ) (hδ' : δ≤1/10) :
    ∃ p : Parts, Paid p M d v δ ∧ ∀ F : Box, ∀ g : ℝ, ∀ hw : W (d*v)≤F.1,
      PacketBoth hw F.2 g δ →
      let e := circuit hm (show 1≤d*v from Nat.mul_pos (by omega) hv) p F
      Enc e M d v (by omega) (7*δ) ∧
      PortAction (dagger e.2) (InteractionLayerNext.Order.column (by omega : 1≤d) 1)
        (Hodge.input (M:=M) (v:=v)) (7*δ) := by
  obtain ⟨p,h,he,hp⟩ := build hm hd hv hδ hδ'
  refine ⟨p,hp,?_⟩
  intro F g hw hf
  have e := circuit_enc (F:=F) hm hd hv (Nat.mul_pos (by omega) hv) hδ.le h he hw hf
  exact ⟨e,e.decode⟩

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Direct End
section

/-! Terminal inverse extension in Algorithm 5.3. The gates connecting
the two recursive interfaces are generated internally. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct
open Model QueryPhysical
open InteractionLayerNext (Installed Printed PortAction)
open RowRecursionPrice (delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowHalvingScale (base)
open PermutationNetwork (job)
open InitLaunch (Domain)
open RowRecursionBoundary (Live)
open AppendInsert (preGood postGood parameter)
open Tail (Body)
variable {V T E F : Machine} {M u s w L K t e G R N r d h v : ℕ} {A B η δ ζ θ ε : ℝ}
  {lib : Library}

theorem preserved (hd : 2 ≤ d) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 1 < θ)
    (he : 0 ≤ ε) (x : Domain M (r+d) w) (hm : 1 ≤ M) {p : Body}
    (htwo : PortAction p.2
      (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1 ≤ d+h by omega) 1)
      (InteractionLayerNext.Order.column (show 1 ≤ d+h by omega) θ) ε) :
    ‖Tail.child hc 1 θ v (weak r d h x)‖ ≤ 1 := by
  let ψ := weak r d h x
  have q := (htwo.reindex (RowRecursionChild.res (M:=M) (r:=r) (c:=d+h) (v:=v))).carry he Tail.badge
  obtain ⟨_,_,q⟩ := q
  have g := (q _ id (fun j => postGood M w r d h v θ ψ j.val)).1
  have hy : ‖Tail.child hc θ θ v ψ‖ ≤ 1 := (Tail.child_norm (by omega) hc hs ht v ψ).trans_eq
    (weak_norm hm hd (by omega) h x)
  simp only [Tail.child,order_eq] at hy ⊢
  exact g.trans_le hy

theorem useful (hd : 2 ≤ d) (hc : 2 ≤ d+h) (ht : 1 < θ) (x : Domain M (r+d) w)
    (hu : 0 ≤ η) (hx : ‖Tail.child hc 1 θ v (weak r d h x)‖ ≤ 1) {q : Body}
    (hq : PortAction q.2 (raw (M:=M) (r:=r) (v:=v) hc) (final hd) η) :
    Maps q (Tail.child hc 1 θ v (weak r d h x)) (narrow hd 1 θ v (weak r d h x)) η := by
  have e : Tail.child hc 1 θ v (weak r d h x) =
      ∑ i : Live M r d v, preGood M w r d h v θ (weak r d h x) i.val • raw hc i :=
    child (by omega) hc ht v x
  rw [e] at hx ⊢
  rw [blank_egress hd θ v x]
  obtain ⟨a,b,f⟩ := hq
  exact ⟨a,b,(f _ id (fun i => preGood M w r d h v θ (weak r d h x) i.val)).2.trans
    (mul_le_of_le_one_right hu hx)⟩

def inverseEnd (T E F : Machine) : Machine := roll T (middle E F)
theorem binary (ht : Printed T) (he : Printed E) (hf : Printed F) : Printed (inverseEnd T E F) :=
  roll_printed ht (middle_printed he hf)

theorem execute (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Installed V lib (L^2) M (base L u+w) G R δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let hc : 2 ≤ 2*delta L u+(base L u-u) := by omega
    let z := job L M u w a i
    Enc (E z) (RowRecursionChild.cap M (2*delta L u+(base L u-u)) (width M u w))
      (2*delta L u+(base L u-u)) (width M u w) (by omega) η →
    Enc (F z) (RowRecursionPrice.boundary L M u w) (2*delta L u) (width M u w) (by omega) ζ →
    Maps (inverseEnd T E F z)
      (RowHalvingPrint.state
        (show 2 ≤ retained L u+(2*delta L u+(base L u-u)) by omega) (by omega) 1 y)
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + (η+ζ)) := by
  intro hd hc z hE hF
  let θ := AppendInsert.parameter L (delta L u)
  let ψ := weak (retained L u) (2*delta L u) (base L u-u) y
  refine roll_action (U:=middle E F) ht hT hn x ha hA hm hs hg hi hm' hL a i y ?_
  let g := RowHalvingScale.extension x
  have s' := (RowRecursionPrice.dimensions g).2.2.1.trans_le
    (g.upper.trans (Nat.mul_le_mul_left 2 g.site))
  have hm₁ := (RowRecursionPrice.scale g).2.2.2
  have hw := (RowRecursionPrice.width_ok g).1
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) g.scale)
  have ht' := AppendInsert.parameter_gt l (RowRecursionPrice.cut_ok g).2.1
  obtain ⟨⟨_,_,h₂,_⟩,_⟩ := Calls.installed ht hT hn g ha hA hm hs hg hi
  have hp : ‖Tail.child hc 1 θ (width M u w) ψ‖ ≤ 1 :=
    preserved (ε:=tolerance A L) (p:=InteractionLayerNext.Rows.execute T 2 (request z)) hd hc s' ht' (Real.exp_pos _).le y hm₁
      (by unfold z; rw [request_eq]; exact h₂)
  rw [middle_eq x E F a i]
  exact useful hd hc ht' y (add_nonneg hη hζ) hp
    (port hm₁ s' hd hc (le_min hm₁ (Nat.mul_pos (by omega) hw)) (Nat.mul_pos (by omega) hw)
      hη hζ hE hF)

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Direct Bill
section

/-! The two encoders are each charged exactly once. The four ordered
changes, both complete converters, and the terminal inverse insertion
are accounted for on the actual printed gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct
open Model SmallUniform
open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance)
open RowExtensionPrinter.Stage (header tagPos)
open Tail (Body)
open SchurSlice (W)
variable {M d c v u w L a b n : ℕ}

theorem frame_bound (_hm : 1≤M) (ha : 1 ≤ a) (h : a ≤ M) : W a ≤ 5*allowance M := by
  have H : M*(bits M+1) ≤ allowance M :=
    Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)
  have r : bits a ≤ bits M+1 :=
    (Nat.clog_mono_right 2 (Nat.succ_le_succ h)).trans (Nat.le_succ _)
  exact (FourierCode.wires_le ha).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 5 h) r).trans_eq (Nat.mul_assoc _ _ _) |>.trans
      (Nat.mul_le_mul_left 5 H))

theorem header_cost (hm : 1 ≤ M) (d c : ℕ) :
    header M ≤ 6*allowance M ∧ (Mark.circuit hm c d).length+6*Mark.room M ≤ 4000*allowance M := by
  have hw : RowRecursionPrint.Split.digitWidth M ≤ bits M+1 := AppendRoute.size_le M
  have hM : M*(bits M+1) ≤ allowance M :=
    Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)
  have h₁ : bits M+1 ≤ allowance M := (Nat.le_mul_of_pos_left _ hm).trans hM
  have h₂ : M ≤ allowance M := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hM
  have h₃ : RowRecursionPrint.Split.span M ≤ allowance M := (Nat.mul_le_mul_left M hw).trans hM
  have h₄ : RowExtensionPrinter.amount M ≤ 36*allowance M := by
    unfold RowExtensionPrinter.amount RowExtensionPrinter.fee countPair sumFee
    have he : M*RowRecursionPrint.Split.digitWidth M ≤ allowance M := h₃
    nlinarith only [hm,h₂,he]
  have h₅ : RowExtensionPrinter.span M (2*M+1) ≤ 2*allowance M :=
    (Nat.add_le_add (Nat.le_of_succ_le h₁) h₃).trans (two_mul _).ge
  have h₆ : Mark.bank M ≤ 41*allowance M := by
    unfold Mark.bank RowExtensionPrinter.space
    omega
  have h₇ : RowExtensionPrinter.cost M (2*M+1) ≤ 870*allowance M := by
    unfold RowExtensionPrinter.cost
    omega
  have h₈ : Mark.blocks M ≤ 86*allowance M := by
    unfold Mark.blocks RowExtensionPrinter.Layout.work Mark.prefixSize RowExtensionPrinter.Stage.size
    omega
  have h₉ : header M ≤ 6*allowance M := by unfold header RowExtensionPrinter.Stage.size; omega
  have h₁₀ : Mark.room M ≤ 95*allowance M := by
    change Mark.blocks M + header M + 2 + 1 ≤ _
    omega
  exact ⟨h₉,by have := Mark.fee hm c d; omega⟩

theorem steps_cost (hm : 1≤M) (hc : c≤2*M) (ha : 1≤RowRecursionChild.cap M c v)
    (hb : 1≤d*v) (hv : d*v≤M) (E F : Body) :
    amount (steps hm d c v ha hb E F) ≤ amount E+amount F+AppendRoute.fee M := by
  have hM : 1 ≤ allowance M := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  have hfee : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  obtain ⟨htag,ht⟩ := header_cost hm d c
  let a := RowRecursionChild.cap M c v
  have hwa := frame_bound hm ha (min_le_left _ _)
  have hwb := frame_bound hm hb hv
  have h₀ : amount (shrink hm c v) ≤ 300*allowance M := by
    have p := widths hm (r:=0) (d:=c) (by omega) (le_refl M)
    have q := widths hm (r:=0) (d:=c) (by omega) (show a ≤ M from min_le_left _ _)
    have z := Resize.cost (tagPos hm) M a c
    change (Resize.circuit (tagPos hm) M a c).length + 6*Resize.bank (header M) M a c ≤ _
    refine (Nat.add_le_add z le_rfl).trans ?_
    unfold Resize.bank
    omega
  have h₁ : amount (leave (header M) (InteractionLayerNext.Rows.directed E true)) ≤
      amount E + 36*allowance M := by
    rw [amount,leave_length]
    change _ + 6*(header M+E.1) ≤ _
    have h' := reverse_amount E
    unfold amount at h' ⊢
    change (InteractionLayerNext.Rows.directed E true).2.length+6*E.1 = _ at h'
    omega
  have h₂ : amount (marks hm d c (W a)) ≤ 5000*allowance M := by
    refine (onHead_fee _ _ _).trans ?_
    change (Mark.circuit hm c d).length+6*Mark.room M+2*(81+15*(header M+W a))+6*W a ≤ _
    unfold a
    omega
  have h₃ : amount (leave (header M) (frames ha hb)) ≤ 400*allowance M := by
    have f := Frames.cost ha hb
    rw [amount,leave_length]
    change (Frames.circuit ha hb).length + 6*(header M+Frames.room (RowRecursionChild.cap M c v) (d*v)) ≤ _
    refine (Nat.add_le_add f le_rfl).trans ?_
    unfold Frames.room
    omega
  have h₄ : amount (leave (header M) F) ≤ amount F + 36*allowance M := by
    rw [amount,leave_length]
    change F.2.length + 6*(header M+F.1) ≤ _
    unfold amount
    omega
  unfold steps
  refine (amount_chain _ _).trans ((Nat.add_le_add h₀ (amount_chain _ _)).trans ?_)
  refine (Nat.add_le_add le_rfl (Nat.add_le_add h₁ (amount_chain _ _))).trans ?_
  refine (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add h₂ (amount_chain _ _)))).trans ?_
  omega

theorem cost (x : RowHalvingScale.Input L M u w) (E F : ℕ → Body) (a i : ℕ) :
    let z := PermutationNetwork.job L M u w a i
    amount (middle E F z) ≤ amount (E z) + amount (F z) + AppendRoute.fee M := by
  let g := RowHalvingScale.extension x
  have q := (RowRecursionPrice.dimensions g).2.2.1.trans_le
    (g.upper.trans (Nat.mul_le_mul_left 2 g.site))
  intro z
  unfold z
  rw [middle_eq x E F a i]
  exact steps_cost _ (by omega) _ _ (RowRecursionPrice.boundary_ok g).2.2 _ _

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Located
section

/-! Both child positions in the generated terminal inverse. These
certificates expose either child with its actual ordinary prefix and
suffix. The residual encoder is traversed backwards. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct
open Model SmallUniform EffectiveLibraryBits
open RowExtensionPrinter.Stage (header_fast tagPos header)
open InteractionLayerNext (Printed chain_printed)
open RowExtension.Integrated (fields fields_fast)
open RowRecursionPrice (delta width)
open RowHalvingScale (base)
open PermutationNetwork (job)
open Tail (Body)
open EffectiveLibraryBinary (nat_sub)
open SchurSlice (W)

section
variable {M D C V : ℕ → ℕ} {E F : ℕ → Body}
def stepsE (m : Fast M) (d : Fast D) (c : Fast C) (v : Fast V)
    (hm : ∀ q, 1 ≤ M q) (ha : ∀ q, 1 ≤ RowRecursionChild.cap (M q) (C q) (V q))
    (hb : ∀ q, 1 ≤ D q*V q) (he : Printed E) (hf : Printed F) :
    Located E (fun q => steps (hm q) (D q) (C q) (V q) (ha q) (hb q) (E q) (F q)) true := by
  have a : Fast (fun q => RowRecursionChild.cap (M q) (C q) (V q)) :=
    RowExtensionPrinter.Stage.clip m (nprod c v)
  have b := nprod d v
  have p := header_fast m
  have hw := Resize.print p m a c (fun q => tagPos (hm q))
  have hw' : Printed (fun q => shrink (hm q) (C q) (V q)) :=
    ⟨Resize.bank_fast p m a c,hw,TMAdjoint.uniform_dagger hw⟩
  have h₂ : Printed (fun q => ⟨Mark.room (M q),Mark.circuit (hm q) (C q) (D q)⟩) := by
    have h := Mark.circuit_print m c d hm
    exact ⟨Mark.room_fast m,h,TMAdjoint.uniform_dagger h⟩
  have h₃ : Printed (fun q => frames (ha q) (hb q)) := by
    have h := Frames.print a b ha hb
    exact ⟨Frames.room_fast a b,h,TMAdjoint.uniform_dagger h⟩
  have tail := chain_printed (onHead_printed p (recordSize_fast.comp a) h₂)
    (chain_printed (leave_printed p h₃) (leave_printed p hf))
  exact ((((Located.at_root (E:=E) he.1).inverse.carry p).after tail).before hw')

def selectE (m : Fast M) (d : Fast D) (c : Fast C) (v : Fast V)
    (he : Printed E) (hf : Printed F) :
    Located E (fun q => select (M q) (D q) (C q) (V q) (E q) (F q)) true := by
  have o := fast_const (α:=ℕ) (1:ℕ)
  exact stepsE (max_fast o m) (max_fast o d) (max_fast o c) (max_fast o v)
    (fun _ => le_max_left _ _)
    (fun _ => le_min (le_max_left _ _) (Nat.mul_pos (guard_pos _) (guard_pos _)))
    (fun _ => Nat.mul_pos (guard_pos _) (guard_pos _)) he hf

def middleE (he : Printed E) (hf : Printed F) : Located E (middle E F) true := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have c := height_fast
  have v : Fast requested := RowHalvingPrint.width_fast fields_fast.fst u sw.snd
  exact selectE (fields_fast.fst.comp request_fast) (fields_fast.snd.snd.comp request_fast)
    (c.comp request_fast) (v.comp request_fast) he hf

def stepsF (m : Fast M) (d : Fast D) (c : Fast C) (v : Fast V)
    (hm : ∀ q, 1 ≤ M q) (ha : ∀ q, 1 ≤ RowRecursionChild.cap (M q) (C q) (V q))
    (hb : ∀ q, 1 ≤ D q*V q) (he : Printed E) (hf : Printed F) :
    Located F (fun q => steps (hm q) (D q) (C q) (V q) (ha q) (hb q) (E q) (F q)) false := by
  have a : Fast (fun q => RowRecursionChild.cap (M q) (C q) (V q)) :=
    RowExtensionPrinter.Stage.clip m (nprod c v)
  have b := nprod d v
  have p := header_fast m
  have hw := Resize.print p m a c (fun q => tagPos (hm q))
  have hw' : Printed (fun q => shrink (hm q) (C q) (V q)) :=
    ⟨Resize.bank_fast p m a c,hw,TMAdjoint.uniform_dagger hw⟩
  have h₁ : Printed (fun q => InteractionLayerNext.Rows.directed (E q) true) :=
    ⟨he.1,he.2.2,TMAdjoint.uniform_dagger he.2.2⟩
  have h₂ : Printed (fun q => ⟨Mark.room (M q),Mark.circuit (hm q) (C q) (D q)⟩) := by
    have h := Mark.circuit_print m c d hm
    exact ⟨Mark.room_fast m,h,TMAdjoint.uniform_dagger h⟩
  have h₃ : Printed (fun q => frames (ha q) (hb q)) := by
    have h := Frames.print a b ha hb
    exact ⟨Frames.room_fast a b,h,TMAdjoint.uniform_dagger h⟩
  have h := ((Located.at_root (E:=F) hf.1).carry p).before (leave_printed p h₃)
  exact (((h.before (onHead_printed p (recordSize_fast.comp a) h₂)).before
    (leave_printed p h₁)).before hw')

def selectF (m : Fast M) (d : Fast D) (c : Fast C) (v : Fast V)
    (he : Printed E) (hf : Printed F) :
    Located F (fun q => select (M q) (D q) (C q) (V q) (E q) (F q)) false := by
  have o := fast_const (α:=ℕ) (1:ℕ)
  exact stepsF (max_fast o m) (max_fast o d) (max_fast o c) (max_fast o v)
    (fun _ => le_max_left _ _)
    (fun _ => le_min (le_max_left _ _) (Nat.mul_pos (guard_pos _) (guard_pos _)))
    (fun _ => Nat.mul_pos (guard_pos _) (guard_pos _)) he hf

def middleF (he : Printed E) (hf : Printed F) : Located F (middle E F) false := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have c := height_fast
  have v : Fast requested := RowHalvingPrint.width_fast fields_fast.fst u sw.snd
  exact selectF (fields_fast.fst.comp request_fast) (fields_fast.snd.snd.comp request_fast)
    (c.comp request_fast) (v.comp request_fast) he hf

variable {T : Program}
def locateE (ht : Printed T) (he : Printed E) (hf : Printed F) :
    Located E (inverseEnd T E F) true :=
  ((middleE he hf).after (recover_printed ht)).before (Tail.beginInverse_printed ht)

def locateF (ht : Printed T) (he : Printed E) (hf : Printed F) :
    Located F (inverseEnd T E F) false :=
  ((middleF he hf).after (recover_printed ht)).before (Tail.beginInverse_printed ht)

end
end FourierSchur.RecursiveCompiler.Direct

end
end

-- Main Physical Assemble
section

/-! Witnesses for the same slot family and the same basis-change calls.
The direct device exponent is three. Uniformity here is only of the
slot family. The bound in this file is not the target exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Ticket clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses machine machine_length
  padding padding_run padding_size factor factor_pos weight_cap logSize clock_budget)
open RecursionNode (scaling)
open InteractionLayerNext (Layer61)
open RowHalvingScale (Bounded)
open TransformReduction (Machine streamCost data lengthAt directed_cost absorb)
open Recursion (radius weight)
open SmallUniform (targetCost)

open RowEncoding (names markers Lock)
open InteractionLayerNext (Rows52 Printed reqM reqN)
open EffectiveLibraryBits (Fast)

def execution (V₀ T : Machine) (K e : ℕ) : Prop :=
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x →
    let L := clock K x
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (lib : Library) (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      (names K x true).Perm (markers K x) ∧ (names K x true).reverse = names K x false ∧
      Billed (Extended (Lock T)) u (2*x.1+k) (names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) (2*x.1+k) (names K x false) ∧
      u.length = k + (machine K (data T) x).length ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧
      Bounded (2*L^6*x.1*((L^2)^e)) (radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
      Billed (Extended lib) u (2*x.1+j) s ∧ Billed (Extended lib) (dagger u) (2*x.1+j) s.reverse ∧
      natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight 3) J c x ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x

theorem assemble {V : Machine} {t K₀ : ℕ} (ht : 2 ≤ t) (hi : hardware V t K₀) :
    ∃ (K e : ℕ) (T : Machine), K₀ ≤ K ∧
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = reqM q * reqN q ^ e) ∧
      Layer61 V T t K e ∧ Rows52 V T t K e ∧ execution V T K e := by
  obtain ⟨N,e,T,hf,hw,hl,hr⟩ := InteractionLayerVoucher.binary_width V ht
  let K := max K₀ N
  have hx : Layer61 V T t K e := fun n hn => hl n ((le_max_right _ _).trans hn)
  refine ⟨K,e,T,le_max_left _ _,hf,hw,hx,
    fun n hn => hr n ((le_max_right _ _).trans hn),?_⟩
  exact RowEncoding.transform (r:=2*t+3) (v:=3) hx (by norm_num)
    (fun L hL hK => tariff hi (by omega) ((le_max_left _ _).trans hK))

theorem direct_bounds {V : Machine} {t K : ℕ} (ht : 2 ≤ t) (hi : hardware V t K) :
    GateBounds.GateTheorem Main.data 5 := by
  apply TransformReduction.panel_gate_bounds (V:=V) (t:=t)
    (by linarith [Rank.omega_le_three]) ht
  refine ⟨2*t+3,K,?_⟩
  intro L hL hK
  rw [show (5:ℝ)-2 = 3 by norm_num]
  exact tariff hi (by omega) (hK.trans (by nlinarith))

end FourierSchur.MainPhysical

end
end

-- Main Physical Boundary
section

/-! Supply the boundary and residual rectangle by explicit narrow calls.
Both use the same global cost constants. Their capacities are accounted
separately. All leaves use the literal tolerance of the row procedure. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainPhysical
open RowRecursionPrice RowExtension
open GateBounds (narrow)
open Recursion (weight)
open scoped Classical
variable {A B D : ℝ} {K N L M u s w d v : ℕ}

def payment (J b A : ℝ) (L n v : ℕ) :=
  weight ((5:ℝ)-2) n v *
  (J * Real.log (2*n/(tolerance A L/80))^b)

theorem actual_narrow (bound : GateBounds.GateTheorem Main.data 5) :
    ∃ J b : ℝ, 0 < J ∧ 0 < b ∧ ∀ {A : ℝ} {L n v : ℕ},
    0 < A → 2 ≤ n → 1 ≤ v →
    (narrow Main.data n v).has (payment J b A L n v) (tolerance A L/80) := by
  obtain ⟨J,b,hj,hb,h⟩ := bound
  refine ⟨J,b,hj,hb,?_⟩
  intro A L n v ha hn hv
  have ht : tolerance A L ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))
  have hp : 0 < tolerance A L := Real.exp_pos _
  obtain ⟨a,C,hc,hs⟩ := (h n 2 v (tolerance A L/80)
    hn le_rfl hv (by positivity) (by linarith)).2.1
  exact ⟨a,C,hc,fun x y hv₀ hu => (hs x y hv₀ hu).1⟩

def multiplier (K : ℕ) (A B : ℝ) := K + ⌈A+1⌉₊ + ⌈B⌉₊ + 1

theorem clocks (h : Input L M u s w) (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (B*L)) (K : ℕ) (A : ℝ) :
    let N := multiplier K A B * L
    K ≤ N ∧ (A+1)*L ≤ N ∧ (M:ℝ) ≤ Real.exp N ∧ ((s+w:ℕ):ℝ) ≤ Real.exp N := by
  intro N
  have hl : 1 ≤ L := (by decide : 1 ≤ 2).trans h.scale
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have ht : (N:ℝ) = (multiplier K A B:ℝ)*L := Nat.cast_mul ..
  have hp : B+1 ≤ (multiplier K A B:ℝ) := by
    refine (add_le_add (Nat.le_ceil B) (le_refl (1:ℝ))).trans ?_
    unfold multiplier
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) ⌈A+1⌉₊]
  have hN : B*L + 1 ≤ N := by
    rw [ht]
    linarith only [hL,mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ L)]
  refine ⟨le_trans (show K ≤ multiplier K A B by unfold multiplier; omega)
    (Nat.le_mul_of_pos_right _ hl),?_,?_,?_⟩
  · rw [ht]
    exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (by unfold multiplier; omega))) (by positivity)
  · exact (Nat.cast_le.mpr h.area).trans (hb.trans (Real.exp_le_exp.mpr (by linarith)))
  · have hw := (RowRecursionPrice.scale h).2.2.1
    have hs : 1 ≤ s := Nat.zero_lt_of_lt h.extend
    have hsum : s+w ≤ 2*(s*w) := by
      rw [two_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right s hw) (Nat.le_mul_of_pos_left w hs)
    have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      ((s+w:ℕ):ℝ) ≤ 2 * ((s*w:ℕ):ℝ) := by exact_mod_cast hsum
      _ ≤ Real.exp 1 * Real.exp (B*L) := mul_le_mul two hb (by positivity) (by positivity)
      _ = Real.exp (B*L+1) := by rw [add_comm,Real.exp_add]
      _ ≤ Real.exp N := Real.exp_le_exp.mpr hN

theorem sizes (h : Input L M u s w) :
    2 ≤ boundary L M u w ∧ 2 ≤ rows L u s ∧ 2 ≤ rows L u s * width M u w := by
  have hv := (width_ok h).1
  obtain ⟨_,hd,_,_,_,_,_,hr,_⟩ := cut_ok h
  have hr' : 2 ≤ rows L u s := by omega
  exact ⟨le_trans (show 2 ≤ 2*delta L u by omega)
    (Nat.le_mul_of_pos_right _ hv),hr',hr'.trans (Nat.le_mul_of_pos_right _ hv)⟩

end FourierSchur.MainPhysical

end
end

-- Main Physical Rows
section

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical RowRecursionPrice RowExtension
open TransformReduction (Machine)
open InteractionLayerNext (Rows52)
open scoped Classical

def rows_run (V T : Machine) (t K e : ℕ) (A B : ℝ) : Prop :=
  ∃ J b C : ℝ, ∃ c : ℕ, ∃ Y : ℝ, ∃ y : ℕ, 0 < J ∧ 0 < b ∧
  ∀ {L M u s w : ℕ}, ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    let N := multiplier K A B * L
    let d := rows L u s
    let v := width M u w
    let F := payment J b A L (boundary L M u w) w
    let E := childFee M d v L (payment J b A L (d*v) v) Y y
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let Q := M*N^e
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ),
      G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      InteractionLayerNext.Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V T lib N L M u s w Q rate H (tolerance A L) bills) ∧
      L^5 * boundary L M u w ≤ 12*M ∧ d*v ≤ 6*M ∧
      Dual lib Q H T N h A E F (tolerance A L) C c

theorem rows_deploy {V T : Machine} {t K e : ℕ}
    (hi : hardware V t K) (ht : 2 ≤ t) (hr : Rows52 V T t K e)
    (A B : ℝ) (ha : 0 < A) : rows_run V T t K e A B := by
  obtain ⟨J,b,hj,hb,hf⟩ := actual_narrow (direct_bounds ht hi)
  obtain ⟨C,c,hc⟩ := RowExtension.physical A B ha
  obtain ⟨Y,y,hy⟩ := child_device A B ha
  refine ⟨J,b,C,c,Y,y,hj,hb,?_⟩
  intro L M u s w h hsize hl hL N d v F E H Q
  obtain ⟨hk,ha',hm,hd⟩ := clocks h hsize K A
  obtain ⟨_,_,hw,hM⟩ := RowRecursionPrice.scale h
  obtain ⟨lib,G,R,δ,hg,hR,hv⟩ := hi N hk M (s+w) hM (by omega) hm hd
  obtain ⟨bills,p⟩ := issue hr hk h ha ha' hm hd hg hv
  obtain ⟨hn,h₁,h₂⟩ := sizes h
  obtain ⟨_,_,_,_,h₃,h₄⟩ := child_ok h
  have he := hy (M:=M) h₁ (width_ok h).1 (by linarith : 1 ≤ (L:ℝ))
    ((Nat.cast_le.mpr h₄).trans hsize) (hf ha h₂ (width_ok h).1)
  have hu := p.run hc h hsize hl hL (Real.exp_pos _).le he (hf ha hn hw)
  exact ⟨lib,G,R,δ,hg,hR,hv,⟨bills,p⟩,(boundary_ok h).2.1,h₃,hu.dual p⟩

end FourierSchur.MainPhysical

end
end

-- Main Physical Four Calls
section

/-! Lemma 6.1 instantiated at the four addresses of Algorithm 5.2.
One installation supplies every position, with the same rate and the
same list of device bills in the ordered and semantic coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical
open QueryPhysical InteractionLayerNext RowExtension
open RowRecursionPrice (Input tolerance)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
variable {V T : Machine} {t K e : ℕ}

def four_calls (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ (A B : ℝ), 0 < A → ∀ {L M u s w : ℕ}, ∀ h : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    let N := multiplier K A B * L
    let z := pack N L M u s w
    let b := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V (interpret T) lib N L M u s w b rate H (tolerance A L) bills) ∧
      RecursiveCompiler.Calls.Family h T N (tolerance A L) ∧
      RecursiveCompiler.Calls.price T 0 z + RecursiveCompiler.Calls.price T 1 z +
        RecursiveCompiler.Calls.price T 2 z + RecursiveCompiler.Calls.price T 3 z ≤
        4*b*(1+rate) + 24*b

theorem compile_four (hi : hardware V t K) (ht : Printed T) (ho : Ordered V T t K e) :
    four_calls V T t K e := by
  intro A B ha L M u s w h hb N z b H
  obtain ⟨hk,hA,hm,hs⟩ := clocks h hb K A
  obtain ⟨_,_,hw,hM⟩ := RowRecursionPrice.scale h
  obtain ⟨lib,G,R,δ,hg,hr,hv⟩ := hi N hk M (s+w) hM (by omega) hm hs
  exact ⟨lib,G,R,δ,hg,hr,hv,issue ho.rows hk h ha hA hm hs hg hv,
    RecursiveCompiler.Calls.installed ht ho hk h ha hA hm hs hg hv⟩

end FourierSchur.MainPhysical

end
end

-- Main Physical Endpoints
section

/-! The printed prefix and suffix of the lower-row extension.  All
vectors share one installation, one clock, one gate cost and one list
of interaction bills.  The intervening insertion is accounted separately. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainPhysical
open QueryPhysical InteractionLayerNext RowExtension
open RowRecursionPrice (Input tolerance delta width)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
open RecursiveCompiler (binaryPass amount Maps entry narrow Labels)
variable {V T : Machine} {t K e : ℕ}

def endpoints (V T : Machine) (t K e : ℕ) : Prop :=
  Printed (binaryPass T) ∧ Printed (RecursiveCompiler.Tail.printer T) ∧
  ∀ (A B : ℝ), 0 < A → ∀ {L M u s w : ℕ}, ∀ x : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ (L:ℝ) →
    let N := multiplier K A B * L
    let z := pack N L M u s w
    let b := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let c := binaryPass T z
    let f := RecursiveCompiler.Tail.printer T z
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V (interpret T) lib N L M u s w b rate H (tolerance A L) bills) ∧
      amount c + amount f ≤ 2*AppendRoute.fee M + 4*b*(1+rate) + 24*b ∧
      ∀ ψ : RowCut.Words (RecursiveCompiler.Labels L M u s w),
        let hd : 2 ≤ 2*delta L u := by have := (RowRecursionPrice.cut_ok x).2.1; omega
        let hc : 2 ≤ 2*delta L u+(s-u) := by omega
        let θ := AppendInsert.parameter L (delta L u)
        let ε := 3*tolerance A L*‖ψ‖
        Maps c (entry hd 1 ψ) (narrow hd 1 θ (width M u w) ψ) ε ∧
        Maps f (RecursiveCompiler.Tail.child hc 1 θ (width M u w) ψ)
          (RecursiveCompiler.Tail.enlarged hc 1 ψ) ε

theorem compile_endpoints (hi : hardware V t K) (ht : Printed T) (ho : Ordered V T t K e) :
    endpoints V T t K e := by
  refine ⟨RecursiveCompiler.binaryPass_printed ht,RecursiveCompiler.Tail.printed ht,?_⟩
  intro A B ha L M u s w x hb hL N z b H c f
  obtain ⟨hk,hA,hm,hs⟩ := clocks x hb K A
  have hm' : (M:ℝ) ≤ Real.exp (B*L) :=
    (Nat.cast_le.mpr x.area).trans hb
  obtain ⟨lib,G,R,δ,hg,hr,hv,book,_⟩ := compile_four hi ht ho A B ha x hb
  have good := RecursiveCompiler.physical ht ho hk x ha hA hm hs hg hv hm' hL
  refine ⟨lib,G,R,δ,hg,hr,hv,book,?_,?_⟩
  · exact (good 0).2.2.1
  · exact fun ψ => (good ψ).2.2.2

end FourierSchur.MainPhysical

end
end
