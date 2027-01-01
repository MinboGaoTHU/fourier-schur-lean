import Reference.Recursion.Twin
import Reference.RowOperations.RowExtensionPrinterChain
import Reference.AlphabetCircuits.GridRequestTM
import Reference.CollectiveSwaps.Paths
import Reference.PulseCircuits.RegisterLoadingFrontTM
import Reference.CircuitPrimitives.PermutationNetworkPair

-- Recursive Compiler Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    key (r+d) (AppendPort.weaken r d h q) = blank q.1 := by sorry

theorem same_record (h : ℕ) (q : Inputs M (r+d) w) (z : HeckeSplit.Residual q.1.val r d) :
    CutInsert.Recorded (AppendPort.weaken r d h q).2.val
      (⟨z.1,InitHalving.jump (by omega) z.2⟩ : HeckeSplit.Residual q.1.val r (d+h))
      q.2.val z := by sorry

theorem active (x : Domain M (r+d) w) (i : Live M r d v)
    (hi : preGood M w r d h v t (weak r d h x) i.val ≠ 0) :
    i.val.1 = blank i.val.2.1 ∧ AppendInsert.join r d h (raised h i).val i.val := by sorry

theorem equal (ht : 1 < t) (x : Domain M (r+d) w)
    (i : Live M r d v) (j : RowRecursionChild.Live M r (d+h) v)
    (e : AppendInsert.join r d h j.val i.val) :
    postGood M w r d h v t (weak r d h x) j.val =
      preGood M w r d h v t (weak r d h x) i.val := by sorry

theorem reindex (hd : 0<d) (ht : 1<t) (x : Domain M (r+d) w)
    (F : RowRecursionChild.Live M r (d+h) v → Space n) :
    ∑ j, postGood M w r d h v t (weak r d h x) j.val • F j =
      ∑ i : Live M r d v, preGood M w r d h v t (weak r d h x) i.val • F (raised h i) := by sorry

theorem child (hd : 0<d) (hc : 2 ≤ d+h) (ht : 1<t) (v : ℕ) (x : Domain M (r+d) w) :
    Tail.child hc 1 t v (weak r d h x) =
      ∑ i : Live M r d v, preGood M w r d h v t (weak r d h x) i.val •
        front (badge (raised h i)) (column hc 1 (RowRecursionChild.res (raised h i))) := by sorry

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Tail Job
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem fits (M r c : ℕ) : r+c ≤ 2*enlarge M r c := by sorry

def height (z : ℕ) :=
  (fields z).2.2+(z.unpair.2.unpair.2.unpair.1-z.unpair.2.unpair.1.unpair.2)
def printer (T : ℕ → Body) (z : ℕ) :=
  let a := fields z
  suffix (le_max_left _ _) (fits a.1 a.2.1 (height z)) (execute T 2 z) (execute T 3 z)

theorem printed {T : ℕ → Body} (hT : Printed T) : Printed (printer T) := by sorry

theorem cost (hm : 1 ≤ M) (hs : r+c ≤ 2*M) (a b : Body) :
    let q := suffix hm hs a b
    q.2.length+6*q.1 ≤ AppendRoute.fee M+(a.2.length+6*a.1)+(b.2.length+6*b.1) := by sorry

def site (M r c : ℕ) (a b : Body) :=
  suffix (le_max_left _ _) (fits M r c) a b

theorem site_ok (hm : 1 ≤ M) (hs : r+c ≤ 2*M) (a b : Body) :
    site M r c a b = suffix hm hs a b := by sorry

theorem exact_job (x : Input L M u s w) (T : ℕ → Body) (K : ℕ) :
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
      (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
    let z := pack K L M u s w
    printer T z = suffix hm hs (execute T 2 z) (execute T 3 z) := by sorry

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
      (enlarged hc 1 ψ) ((2*ε+Real.exp (-A*L))*‖ψ‖) := by sorry

end FourierSchur.RecursiveCompiler.Tail

end
end

-- Recursive Compiler Explicit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PortAction (first N d v S).2 initial (RectMiddle.full (N:=N) (v:=v) hd) ε := by sorry

theorem column_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (src (N:=N) (v:=v) hd) dst ε)
    (T : ∀ i : Item N d v, Tableaux.SYT i.r) :
    PortAction (column N d S).2 (fun i => columns hd i (T i)) (fun i => RectWalk.projected hd i (T i)) ε := by sorry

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
      (ε+ε) := by sorry

structure Ready (p : Parts) (N d v : ℕ) (hd : 2≤d) (δ : ℝ) : Prop where
  create : PortAction p.create.2 (fun i : Item N d v => ket i.input) initial 0
  coset : Wiring p.coset N d v hd δ
  hodge : PortAction p.hodge.2 (RectMiddle.full (N:=N) (v:=v) hd) (RectMiddle.lower hd) δ
  replace : Replace p.replace N d v hd

theorem core_run (hd : 2≤d) (he : 0≤δ) {p : Parts} (h : Ready p N d v hd δ)
    (hw : W N≤F.1) (hf : PacketBoth hw F.2 G δ) :
    PortAction (core N d v p F).2 (fun i : Item N d v => ket i.input) (fun i => i.final hd) (7*δ) := by sorry

theorem raw (hd : 2≤d) (hv : 1≤v) (he : 0≤δ) {p : Parts} (h : Ready p (d*v) d v hd δ)
    (hw : W (d*v)≤F.1) (hf : PacketBoth hw F.2 G δ) :
    PortAction (core (d*v) d v p F).2
      (fun q : RectEncoder.Label (d*v) d v => ket (RectEncoder.input q))
      (RectEncoder.output (by omega)) (7*δ) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Direct Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∑ i : Live M r d v, preGood M w r d h v t (weak r d h x) i.val • final hd i := by sorry

def shrink (hm : 1 ≤ M) (c v : ℕ) : Body :=
  ⟨Resize.bank (header M) M (RowRecursionChild.cap M c v) c,Resize.circuit (tagPos hm) M (RowRecursionChild.cap M c v) c⟩

theorem shrink_one (hm : 1 ≤ M) (hc : 2 ≤ d+h) (i : Live M r d v) :
    run (shrink hm (d+h) v).2
      (ReachPad (Resize.left (header M) M (RowRecursionChild.cap M (d+h) v) (d+h)) (raw hc i)) =
      ReachPad (Resize.right (header M) M (RowRecursionChild.cap M (d+h) v) (d+h))
        (front (badge (raised h i)) (output (by omega) (right h i))) := by sorry

def marks (hm : 1 ≤ M) (d c n : ℕ) : Body :=
  onHead (header M) n ⟨Mark.room M,Mark.circuit hm c d⟩

theorem remap (hm : 1 ≤ M) (hs : r+(d+h) ≤ 2*M) (i : Live M r d v) :
    run (Mark.circuit hm (d+h) d) (ReachPad (Mark.small M) (ket (badge (raised h i)))) =
      ReachPad (Mark.small M) (ket (badge (raised 0 i))) := by sorry

def frames (ha : 1 ≤ c) (hb : 1 ≤ d) : Body := ⟨Frames.room c d,Frames.circuit ha hb⟩
theorem rows (h : ℕ) (i : Live M r d v) (ha : 1 ≤ RowRecursionChild.cap M (d+h) v) (hb : 1 ≤ d*v) :
    run (Frames.circuit ha hb) (ReachPad (Frames.source _ _) (ket (RectEncoder.input (right h i)))) =
      ReachPad (Frames.target _ _) (ket (RectEncoder.input (left i))) := by sorry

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
      (raw (M:=M) (r:=r) (v:=v) hc) (final hd) (ε+δ) := by sorry

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Return
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    RowHalvingPrint.state (show 2 ≤ r+(d+h) by omega) (by omega) 1 x := by sorry

def beginInverse (T : ℕ → Body) (z : ℕ) : Body := directed (printer T (request z)) true

theorem beginInverse_printed {T : ℕ → Body} (hT : Printed T) : Printed (beginInverse T) := by sorry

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
      (child hc 1 t (width M u w) ψ) (2*ε+Real.exp (-A*L)) := by sorry

end FourierSchur.RecursiveCompiler.Tail

end
end

-- Recursive Compiler Build
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ p : Box, Link p x y δ ∧ (p.2.length : ℝ) ≤ g ∧ p.1 ≤ max n m+2*p.2.length := by sorry

def limit (a b k : ℕ) := k + 6*(max a b+2*k)
def bill (C : Box) := C.2.length+6*C.1

theorem paid {C : Box} (h : (C.2.length:ℝ) ≤ k) (e : C.1 ≤ max n m+2*C.2.length) :
    bill C ≤ limit n m k := by sorry

theorem gates (h : Move x y k δ) :
    ∃ C : Box, PortAction C.2 x y δ ∧ bill C ≤ limit n m k := by sorry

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
    ∃ C, Output C M d v hd ∧ bill C ≤ changeBill M d v := by sorry

theorem build (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (hδ : 0<δ) (hδ' : δ ≤ 1/10) :
    ∃ p : Parts, Ready p (d*v) d v hd δ ∧ Output p.change M d v (by omega) ∧ Paid p M d v δ := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Combined
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem amount_chain (p q : Cell) : amount (chain p q) ≤ amount p+amount q := by sorry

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
    Maps (Tail.printer T z) (Tail.child hc 1 θ (width M u w) ψ) (Tail.enlarged hc 1 ψ) ε := by sorry

def roll (T U : Machine) (z : ℕ) :=
  chain (Tail.beginInverse T z) (chain (U z) (recover T z))

theorem roll_printed (ht : Printed T) (hu : Printed U) : Printed (roll T U) := by sorry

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
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + η) := by sorry

theorem reverse_amount (p : Cell) : amount (InteractionLayerNext.Rows.directed p true) = amount p := by sorry

theorem roll_amount (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Installed V lib (L^2) M (base L u+w) G R δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (U : Machine) (a i : ℕ) :
    let z := job L M u w a i
    amount (roll T U z) ≤ amount (U z) + 2*AppendRoute.fee M +
      4*(M*(L^2)^e)*(1+R) + 24*(M*(L^2)^e) +
      (81+15*(RowExtensionPrinter.Stage.pairSize M + RowHalvingPrint.pairBits M u)) := by sorry

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Direct Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Printed (fun q => steps (hm q) (D q) (C q) (V q) (ha q) (hb q) (E q) (F q)) := by sorry

theorem guard_pos (n : ℕ) : 0 < max 1 n := by sorry

theorem height_fast : Fast Tail.height := by sorry

def select (M d c v : ℕ) (E F : Body) :=
  steps (M:=max 1 M) (le_max_left _ _) (max 1 d) (max 1 c) (max 1 v)
    (le_min (le_max_left _ _) (Nat.mul_pos (guard_pos _) (guard_pos _)))
    (Nat.mul_pos (guard_pos _) (guard_pos _)) E F

theorem select_printed (m : Fast M) (d : Fast D) (c : Fast C) (v : Fast V)
    (he : Printed E) (hf : Printed F) :
    Printed (fun q => select (M q) (D q) (C q) (V q) (E q) (F q)) := by sorry

def requested (z : ℕ) :=
  width (fields z).1 z.unpair.2.unpair.1.unpair.2 z.unpair.2.unpair.2.unpair.2

def middle (E F : ℕ → Body) (x : ℕ) :=
  let z := request x
  select (fields z).1 (fields z).2.2 (Tail.height z) (requested z) (E x) (F x)

theorem middle_printed (he : Printed E) (hf : Printed F) : Printed (middle E F) := by sorry

end

theorem select_eq {M d c v : ℕ} (hm : 1≤M) (hd : 1≤d) (hc : 1≤c) (hv : 1≤v) (E F : Body) :
    select M d c v E F = steps hm d c v (le_min hm (Nat.mul_pos hc hv)) (Nat.mul_pos hd hv) E F := by sorry

theorem middle_eq {L M u w : ℕ} (x : RowHalvingScale.Input L M u w) (E F : ℕ → Body) (a i : ℕ) :
    let hm := (RowRecursionPrice.scale (RowHalvingScale.extension x)).2.2.2
    let hd : 1 ≤ 2*delta L u := (by have := (RowRecursionPrice.cut_ok (RowHalvingScale.extension x)).2.1; omega)
    let hc : 1 ≤ 2*delta L u+(base L u-u) := by omega
    let hv := (RowRecursionPrice.width_ok (RowHalvingScale.extension x)).1
    let z := job L M u w a i
    middle E F z = steps hm (2*delta L u) (2*delta L u+(base L u-u)) (width M u w)
      (le_min hm (Nat.mul_pos hc hv)) (Nat.mul_pos hd hv) (E z) (F z) := by sorry

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun q => ket (path q)) 0 := by sorry

theorem circuit_enc (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hn : 1≤d*v)
    (hδ : 0≤δ) (h : Ready p (d*v) d v hd δ) (he : Output p.change M d v (by omega))
    (hw : W (d*v)≤F.1) (hf : PacketBoth hw F.2 g δ) :
    Enc (circuit hm hn p F) M d v (by omega) (7*δ) := by sorry

theorem exists_parts (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hδ : 0<δ) (hδ' : δ≤1/10) :
    ∃ p : Parts, Paid p M d v δ ∧ ∀ F : Box, ∀ g : ℝ, ∀ hw : W (d*v)≤F.1,
      PacketBoth hw F.2 g δ →
      let e := circuit hm (show 1≤d*v from Nat.mul_pos (by omega) hv) p F
      Enc e M d v (by omega) (7*δ) ∧
      PortAction (dagger e.2) (InteractionLayerNext.Order.column (by omega : 1≤d) 1)
        (Hodge.input (M:=M) (v:=v)) (7*δ) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Direct End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖Tail.child hc 1 θ v (weak r d h x)‖ ≤ 1 := by sorry

theorem useful (hd : 2 ≤ d) (hc : 2 ≤ d+h) (ht : 1 < θ) (x : Domain M (r+d) w)
    (hu : 0 ≤ η) (hx : ‖Tail.child hc 1 θ v (weak r d h x)‖ ≤ 1) {q : Body}
    (hq : PortAction q.2 (raw (M:=M) (r:=r) (v:=v) hc) (final hd) η) :
    Maps q (Tail.child hc 1 θ v (weak r d h x)) (narrow hd 1 θ v (weak r d h x)) η := by sorry

def inverseEnd (T E F : Machine) : Machine := roll T (middle E F)
theorem binary (ht : Printed T) (he : Printed E) (hf : Printed F) : Printed (inverseEnd T E F) := by sorry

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
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + (η+ζ)) := by sorry

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Direct Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem frame_bound (_hm : 1≤M) (ha : 1 ≤ a) (h : a ≤ M) : W a ≤ 5*allowance M := by sorry

theorem header_cost (hm : 1 ≤ M) (d c : ℕ) :
    header M ≤ 6*allowance M ∧ (Mark.circuit hm c d).length+6*Mark.room M ≤ 4000*allowance M := by sorry

theorem steps_cost (hm : 1≤M) (hc : c≤2*M) (ha : 1≤RowRecursionChild.cap M c v)
    (hb : 1≤d*v) (hv : d*v≤M) (E F : Body) :
    amount (steps hm d c v ha hb E F) ≤ amount E+amount F+AppendRoute.fee M := by sorry

theorem cost (x : RowHalvingScale.Input L M u w) (E F : ℕ → Body) (a i : ℕ) :
    let z := PermutationNetwork.job L M u w a i
    amount (middle E F z) ≤ amount (E z) + amount (F z) + AppendRoute.fee M := by sorry

end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Located
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Layer61 V T t K e ∧ Rows52 V T t K e ∧ execution V T K e := by sorry

theorem direct_bounds {V : Machine} {t K : ℕ} (ht : 2 ≤ t) (hi : hardware V t K) :
    GateBounds.GateTheorem Main.data 5 := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (narrow Main.data n v).has (payment J b A L n v) (tolerance A L/80) := by sorry

def multiplier (K : ℕ) (A B : ℝ) := K + ⌈A+1⌉₊ + ⌈B⌉₊ + 1

theorem clocks (h : Input L M u s w) (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (B*L)) (K : ℕ) (A : ℝ) :
    let N := multiplier K A B * L
    K ≤ N ∧ (A+1)*L ≤ N ∧ (M:ℝ) ≤ Real.exp N ∧ ((s+w:ℕ):ℝ) ≤ Real.exp N := by sorry

theorem sizes (h : Input L M u s w) :
    2 ≤ boundary L M u w ∧ 2 ≤ rows L u s ∧ 2 ≤ rows L u s * width M u w := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (A B : ℝ) (ha : 0 < A) : rows_run V T t K e A B := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Four Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    four_calls V T t K e := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Endpoints
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    endpoints V T t K e := by sorry

end FourierSchur.MainPhysical

end
end
