import FourierSchur.PulseCircuits.RegisterLoadingCut
import FourierSchur.CircuitAssembly.PhysicalIdle
import FourierSchur.PulseCircuits.RetainedRegistersPath
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.PulseCircuits.CircuitPrinterAssemble
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.PulseCircuits.RegisterBusProgram
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.Interactions.LedgerChosen

-- Register Loading Patch
section

/-! Tile the on-wire cut controller over a complete bucket. The mux
reads both signed clocks, and takes its selector from the sorted notice.
The data input is the low part of each full shifted word. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform A2TM EffectiveLibraryBits Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open InteractionLayerRoute
open InteractionLayerEvolve (lane)
variable {n N K j w b p : ℕ} {H : DataBank} {F : Bool → ℕ → ℕ} {D : Bool → DataBank}
  {X Y : ℕ → ℕ} {v : ℕ → Bool}

def patchCost (p K j : ℕ) := count (2*p+4) ((K+K)*1+(K+K)*Nat.clog 2 j)
def patchBank (n p K j i : ℕ) := bank (n+patchCost p K j*i) (2*p+4) ((K+K)*1)
def patchPorts (K j i : ℕ) (F : Bool → ℕ → ℕ) (D : Bool → DataBank) :=
  joinAt ((K+K)*1) (maskPort i K F) (digitPort i K (Nat.clog 2 j) D)
def patchRows (n p K j : ℕ) (H : DataBank) (X Y : ℕ → ℕ) (F : Bool → ℕ → ℕ)
    (D : Bool → DataBank) :=
  tile (patchCost p K j) (fun i => runRows (n+patchCost p K j*i) (2*p+4)
    (H i 0) (H i 1) (H i 2) X Y (patchPorts K j i F D))

theorem patch_safe (hh : Available n N 3 H) (hx : Accepts n (2*p+4) X)
    (hy : Accepts n (2*p+4) Y) (hf : ∀ c, Accepts n (N*K) (F c))
    (hd : ∀ c, Available n (N*K) b (D c)) (hj : Nat.clog 2 j ≤ b) :
    Live n (patchCost p K j*N) (patchRows n p K j H X Y F D) := by
  apply tile_safe
  intro i hi
  have hl := Nat.le_add_right n (patchCost p K j*i)
  have hm := maskPort_safe (F:=F) ⟨i,hi⟩ hf
  have hu := digitPort_safe (D:=D) (K:=K) (b:=Nat.clog 2 j) (N:=N) ⟨i,hi⟩
    (fun c l hs u he => hd c l hs u (he.trans_le hj))
  exact safe ((hh i hi _ (by decide)).trans_le hl) ((hh i hi _ (by decide)).trans_le hl)
    ((hh i hi _ (by decide)).trans_le hl) (hx.weaken hl) (hy.weaken hl) ((join_safe hm hu).weaken hl)

theorem patch_before (n p K j N : ℕ) :
    Available (n+patchCost p K j*N) N (InteractionLayerNext.Slot.width p K j) (patchBank n p K j) := by
  intro i hi
  apply (bank_safe (n+patchCost p K j*i) (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)).weaken
  change n+patchCost p K j*i+patchCost p K j ≤ _
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem switch_digits (x : RoutingRecord.Word 2) : RectMark.digits 2 x = BitCircuit.code (switch.symm x) := by
  rw [← switch.apply_symm_apply x]
  simp only [Equiv.symm_apply_apply]
  exact (RectMark.digits 2).apply_symm_apply _

theorem patch_run {h : Fin N → Cell 2} {f : Bool → Fin (N*K) → Cell b} (t : ClockPair p)
    (hh : ∀ i : Fin N, Reads v (H i.val) (code (h i)))
    (hx : Reads v X (code t.1)) (hy : Reads v Y (code t.2))
    (hf : ∀ c (i : Fin (N*K)), v (F c i.val) = (f c i).1)
    (hd : ∀ c (i : Fin (N*K)), Encodes v b (D c i.val) (f c i).2.val) (hj : Nat.clog 2 j ≤ b)
    (hr : Runs n (patchCost p K j*N) (patchRows n p K j H X Y F D) v) (a : Fin N) :
    let r := receive N K h (f false) (f true) a
    Reads v (patchBank n p K j a.val)
      (out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
        (code t.1) (code t.2) (maskInput r) (lowLetters j r)) := by
  intro r
  have he : Reads v (beyond 1 (H a.val)) (code (switch.symm (h a).2)) := by
    rw [← switch_digits]
    exact fun i => (hh a).parts.2 (Fin.cast (SortedJoin.width_word _).symm i)
  have h₁ : v (H a.val 0) = r.1.1 := (hh a).parts.1 0
  have h₂ : v (H a.val 1) = (switch.symm r.1.2).1 := he.parts.1 0
  have h₃ : v (H a.val 2) = (switch.symm r.1.2).2 := he.parts.2 0
  have hm : Reads v (maskPort a.val K F) (maskInput r) :=
    mask_read (f:=fun c i => (f c i).1) a hf
  have hl : Reads v (digitPort a.val K (Nat.clog 2 j) D) (lowLetters j r) := by
    apply hot_read
    intro l u
    rw [dual_at a]
    have hu := hd (lane K l).1 (finProdFinEquiv (a,(lane K l).2)) u.val (u.isLt.trans_le hj)
    have hs : (f (lane K l).1 (finProdFinEquiv (a,(lane K l).2))) = InteractionLayerRoute.field r l := by
      unfold InteractionLayerRoute.field
      cases (lane K l).1 <;> rfl
    rw [hs] at hu
    exact hu
  have hv := evaluate hx hy (hm.joined hl) (tile_run hr a.val a.isLt)
  rw [h₁,h₂,h₃] at hv
  exact hv

end FourierSchur.RegisterLoading

end
end

-- Register Loading Turn
section

/-! A full bucket of turns in a single generated network. Starting at
the computed marks, a clock and the letter bank, output all physical
slots, including the masks and the zero-time slots with absent ranks. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open QueryScan (marks Input len)
open QueryCapacity (buckets)
open InteractionLayerRoute (fullBits)
open InteractionLayerNext.Slot (payload payload_at)
open InteractionLayerDynamic (Buffer sheet packet buffer packet_code packet_sign sheet_exact)
open ElementaryFixed (W quant)
open RectMark (digits addr)
variable {S : Type} {n z p d w M N K : ℕ} {A Y : DataBank} {T : ℕ → ℕ}
    {v : ℕ → Bool}

def turnCount (M N K p d : ℕ) :=
  bookCount M N (2*p+4) + shelfCount M N K (Nat.clog 2 d)

def turnRows (n z M N K p d : ℕ) (A : DataBank) (T : ℕ → ℕ) (Y : DataBank) :=
  concatAt (bookCount M N (2*p+4)) (bookRows n z M N K (2*p+4) A (fun _ => T))
    (shelfRows (n+bookCount M N (2*p+4)) z M N K (Nat.clog 2 d) A Y)

def turnCell (n z M N K p d a : ℕ) :=
  let t := n+bookCount M N (2*p+4)
  let b := Nat.clog 2 d
  joinAt (2*p+4+(1+(K+K)*1))
    (joinAt (2*p+4) (beyond 1 (bookCell n M N (2*p+4) a))
      (joinAt 1 (fun _ => z) (maskPort a K (shelfFlag t M N K b))))
    (digitPort a K b (shelfWord t M N K b))

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
  (ht : Accepts n (2*p+4) T) (hy : Available n (2*M) (Nat.clog 2 d) Y)
include hz ha ht hy

theorem turn_safe (N K : ℕ) :
    Live n (turnCount M N K p d) (turnRows n z M N K p d A T Y) := by
  have hm := Nat.le_add_right n (bookCount M N (2*p+4))
  exact concat_safe (book_safe (Y:=fun _ => T) hz ha (fun _ _ => ht) N K)
    (shelf_safe (hz.trans hm) (raiseBank ha hm) (raiseBank hy hm) N K)

theorem turn_before (N K : ℕ) : Available (n+turnCount M N K p d) N
    (InteractionLayerNext.Slot.width p K d) (turnCell n z M N K p d) := by
  rw [turnCount,← Nat.add_assoc]
  intro i hi
  have hm := Nat.le_add_right n (bookCount M N (2*p+4))
  have he := Nat.le_add_right (n+bookCount M N (2*p+4)) (shelfCount M N K (Nat.clog 2 d))
  have hd := shelf_before (hz.trans hm) (raiseBank ha hm) (raiseBank hy hm) N K
  have hb := book_before (Y:=fun _ => T) (M:=M) (b:=2*p+4) hz (fun _ _ => ht) N i hi
  have hs : Accepts (n+bookCount M N (2*p+4)+shelfCount M N K (Nat.clog 2 d)) 1
      (fun _ => z) := fun _ _ => by dsimp only; omega
  exact join_safe (join_safe ((split_safe hb).2.weaken he) (join_safe hs
    (maskPort_safe (F:=shelfFlag _ M N K (Nat.clog 2 d)) ⟨i,hi⟩ (fun c => (hd c).1))))
    (digitPort_safe (D:=shelfWord _ M N K (Nat.clog 2 d)) ⟨i,hi⟩ (fun c => (hd c).2))

end

def turnCode (r : Buffer N p K d) (a : Fin N) : Bits (InteractionLayerNext.Slot.width p K d) :=
  let u := sheet r a
  join (join (digits (2*p+4) u.1) (join (code false) (masks u.2.1 u.2.2.1)))
    ((GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 d))).symm
      (fun i => digits (Nat.clog 2 d) (u.2.2.2 i)))

theorem turn_eq {q : Input (2*M) w} (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) (t : ℝ) (e : Fin (2*M) ≃ S) (x : S → Fin d) :
    turnCode (buffer q (quant p t) (x ∘ e) K N) a = payload
      (fullBits p (fun _ => t) q e ⟨0,hd⟩ (fun _ => false) x) ⟨K,d,a.val⟩ := by
  let u := packet hd q (quant p t) e x K a.val
  have he : u.1.2.1 = false := packet_sign _ _ _ _ _ _ _
  rw [payload_at _ _ u (packet_code hd q e x p hq t K a.val),turnCode,
    sheet_exact hd q (quant p t) e x hq hk a ha]
  simp only [InteractionLayerDynamic.fields,clock_addr,letter_addr,InteractionLayerNext.Slot.code₀,
    he,masks]
  rfl

theorem turn_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (t : W p) (x : Tableaux.Word (2*M) d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (ht : Reads v T (code t))
    (hy : ∀ i : Fin (2*M), Reads v (Y i.val) (code (x i)))
    (hr : Runs n (turnCount M N K p d) (turnRows n z M N K p d A T Y) v) (a : Fin N) :
    Reads v (turnCell n z M N K p d a.val) (turnCode (buffer q t x K N) a) := by
  obtain ⟨hb,hs⟩ := concat_run hr
  have hw := book_run (Y:=fun _ => T) q hk hn (fun _ => addr t) hz ha
    (fun _ => encoded_addr ht) hb a
  have hc : Reads v (beyond 1 (bookCell n M N (2*p+4) a.val))
      (digits (2*p+4) ((buffer q t x K N).1 a).2) :=
    fun i => hw.parts.2 (Fin.cast (SortedJoin.width_word _).symm i)
  have h := shelf_run q hk hn (fun i => addr (x i)) hz ha
    (fun i => encoded_addr (hy i)) hs
  let r := buffer q t x K N
  let cell := fun (c : Bool) (j : Fin (N*K)) => (if c then r.2.2 else r.2.1) j
  let b := Nat.clog 2 d
  let m := n+bookCount M N (2*p+4)
  have hf : ∀ c (i : Fin (N*K)), v (shelfFlag m M N K b c i.val) = (cell c i).1 := by
    intro c i
    cases c
    · exact (h false i).1
    · exact (h true i).1
  have hd : ∀ c (i : Fin (N*K)), Encodes v b (shelfWord m M N K b c i.val) (cell c i).2.val := by
    intro c i
    cases c
    · exact (h false i).2
    · exact (h true i).2
  have he : Reads v (fun _ => z) (code false) := fun _ => hz.1
  exact (hc.joined (he.joined (mask_read (F:=shelfFlag m M N K b) (f:=fun c i => (cell c i).1) a hf))).joined
    (digit_read (D:=shelfWord m M N K b) (f:=fun c i => (cell c i).2) a hd)

end FourierSchur.RegisterLoading

end
end

-- Register Loading Cost TM
section

/-! The printer uses binary arithmetic on M and the three word widths. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
variable {M t s : ℕ → ℕ}

theorem extent_fast (hm : Fast M) (ht : Fast t) :
    Fast (fun q => extent (M q) (t q)) :=
  nplus (nplus (nprod (fast_const 2) (clog_fast.comp
    (nplus (nprod (fast_const 2) (nprod (fast_const 2) hm)) (fast_const 1))))
    (fast_const 2)) ht

theorem price_fast (hm : Fast M) (hs : Fast s) : Fast (fun q => price (M q) (s q)) := by
  have ha := nprod (fast_const 6) hm
  have hb := clog_fast.comp (nplus ha (fast_const 1))
  have hw := nplus (nplus hs (nprod (fast_const 2) hb)) (fast_const 2)
  have ht := nprod (fast_const 2) (nplus (fast_const 1) (nprod (fast_const 11) hw))
  have hh := nprod ha (nprod ht (nprod hb hb))
  have he := nplus (nplus (fast_const 2) hh)
    (nprod (nprod (fast_const 60) (nplus hs (fast_const 1))) ha)
  simpa only [price,sorting,pow_two] using he

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Return TM
section

/-! Binary slot addresses and a common price for the inverse join. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast bits_fast)
open RegisterLoading (price extent restoreCost indexCount_fast pullCount_fast lookupFlag_fast
  lookupBank_fast pick_fast indexRows_fast indexCell_fast pullRows_fast stripePort_fast conj_fast)
open QueryKey (bits)

theorem return_rate {M K j d s : ℕ} (hm : 0 < M) (hw : extent M (Nat.clog 2 j) ≤ s)
    (hd : bits d ≤ s) : returnCount M K j d ≤ 22*price M s := by
  have h := RegisterLoading.gather_rate (K:=K) hm (Nat.div_le_self (4*M) K)
    (Nat.div_mul_le_self _ _) hw
  have h₁ : noticeCount (2*M) d ≤ price M s := by
    rw [notice_count]
    have he := Nat.mul_le_mul (by omega : 33*bits d+12 ≤ 60*(s+1)) (by omega : 2*M ≤ 6*M)
    unfold price
    omega
  have h₂ : restoreCount (2*M) d ≤ price M s := by
    rw [restore_count]
    have he := Nat.mul_le_mul (by omega : 9*bits d+1 ≤ 60*(s+1)) (by omega : 2*M ≤ 6*M)
    unfold price
    omega
  have h₃ : 2*(2*M) ≤ price M s := by
    have he := Nat.mul_le_mul (by omega : 2 ≤ 60*(s+1)) (by omega : 2*M ≤ 6*M)
    unfold price
    omega
  unfold returnCount restoreCost
  omega

variable {n z M K j d p i : ℕ → ℕ} {A B X : ℕ → DataBank} {c : ℕ → Bool}

theorem rawCost_fast (hm : Fast M) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => restoreCost (M q) (K q) (j q)) := by
  have ht := TMDiv.nat_div.comp ((nprod (fast_const 4) hm).pair hk)
  exact nplus (indexCount_fast hm ht) (pullCount_fast hm ht hk (clog_fast.comp hj))

theorem rawRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hk : Fast K) (hj : Fast j)
    (hp : Fast p) (ha : BinaryBank A) (hb : BinaryBank B) (hc : Fast c) :
    TableRows (fun q =>
      RegisterLoading.restoreRows (n q) (z q) (M q) (K q) (j q) (p q) (A q) (B q) (c q)) := by
  have ht := TMDiv.nat_div.comp ((nprod (fast_const 4) hm).pair hk)
  have hu := indexCount_fast hm ht
  exact fun {_} hi => concat_fast hu (indexRows_fast hn hz hm ht hk ha)
    (pullRows_fast (nplus hn hu) hz hm ht hk (clog_fast.comp hj) ha
      (indexCell_fast hn hm ht) (stripePort_fast hp hk hj hb hc) hc) hi

theorem rawFlag_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) :
    TableBits (fun q => RegisterLoading.restoreFlag (n q) (M q) (K q) (j q)) := by
  have ht := TMDiv.nat_div.comp ((nprod (fast_const 4) hm).pair hk)
  intro a ha
  exact RegisterLoading.lookupFlag_fast (nplus hn (indexCount_fast hm ht)) (nprod ht hk)
    (nprod (fast_const 2) hm) (pick_fast hm) (clog_fast.comp hj) ha

theorem rawWord_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) :
    BinaryBank (fun q => RegisterLoading.restoreWord (n q) (M q) (K q) (j q)) := by
  have ht := TMDiv.nat_div.comp ((nprod (fast_const 4) hm).pair hk)
  intro a ha b hb
  exact RegisterLoading.lookupBank_fast (nplus hn (indexCount_fast hm ht)) (nprod ht hk)
    (nprod (fast_const 2) hm) (pick_fast hm) (clog_fast.comp hj) ha hb

theorem returnCount_fast (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    Fast (fun q => returnCount (M q) (K q) (j q) (d q)) := by
  have ht := nprod (fast_const 2) hm
  exact nplus (rawCost_fast hm hk hj) (nplus (noticeCount_fast ht hd)
    (nplus (restoreCount_fast ht hd) (nprod (fast_const 2) ht)))

theorem mid_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    Fast (fun q => returnMid (n q) (M q) (K q) (j q) (d q)) :=
  nplus (nplus hn (rawCost_fast hm hk hj)) (noticeCount_fast (nprod (fast_const 2) hm) hd)

theorem returnFlag_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    TableBits (fun q => returnFlag (n q) (M q) (K q) (j q) (d q)) :=
  fun {_} hi => nplus (nplus (nplus (mid_fast hn hm hk hj hd)
    (restoreCount_fast (nprod (fast_const 2) hm) hd)) (nprod (fast_const 2) hi)) (fast_const 1)

theorem returnBank_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    BinaryBank (fun q => returnBank (n q) (M q) (K q) (j q) (d q)) :=
  restoreBank_fast (mid_fast hn hm hk hj hd) hd

theorem returnRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hk : Fast K) (hj : Fast j)
    (hd : Fast d) (hp : Fast p) (ha : BinaryBank A) (hb : BinaryBank B)
    (hx : BinaryBank X) (hc : Fast c) : TableRows (fun q =>
      returnRows (n q) (z q) (M q) (K q) (j q) (d q) (p q) (A q) (B q) (X q) (c q)) := by
  have ht := nprod (fast_const 2) hm
  have hu := nplus hn (rawCost_fast hm hk hj)
  have hr := mid_fast hn hm hk hj hd
  have hv := restoreCount_fast ht hd
  intro a h
  apply concat_fast (rawCost_fast hm hk hj) (rawRows_fast hn hz hm hk hj hp ha hb hc) _ h
  intro b h'
  apply concat_fast (noticeCount_fast ht hd) (noticeRows_fast hu ht hd hj hx) _ h'
  intro l hl
  apply concat_fast hv (restoreRows_fast hr ht hd hj hx (rawWord_fast hn hm hk hj)) _ hl
  intro u he
  apply tile_fast (fast_const 2) he
  intro r s h₁ h₂
  have hw := bits_fast hd
  exact conj_fast (nplus (nplus hr hv) (nprod (fast_const 2) h₁))
    (testOut_fast (nplus (nplus (nplus hu (fast_const 2)) (nprod (fee_fast hw) h₁))
      (diffFee_fast hw)) hw) (rawFlag_fast hn hm hk hj h₁) h₂

end FourierSchur.CircuitPrinter.Channel

end
end

-- Main Physical Driver
section

/-! The two-word public request uses the last two fields for the
rescaling budget and the number of retained clock wires. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open CircuitPrinter (step Family)
open CircuitPrinter.Planes (register)
open InteractionLayerGeneral (Calls eq61)
open QueryPhysical (Library)
open InteractionLayerShare (Positive)
variable {N M d w D B a G R t b : ℕ} {T V : Family}
  {H δ ε : ℝ} {lib : Library} {J : Type} [Fintype J] {τ : J → Bits a}

def driver (T : Family) (q : ℕ) :=
  wrap (reqM q) (reqd q) (reqb q) (rotor (reqb q) (shift (reqD q) (reqa q))
    (T (address (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q))))

theorem driver_print (hp : Printed T) : Printed (driver T) :=
  wrap_print reqM_fast reqd_fast reqb_fast
    (rotor_print (hp.reindex (address_fast reqN_fast reqM_fast reqd_fast reqw_fast
      reqD_fast reqa_fast reqb_fast)) reqb_fast (shift_fast reqD_fast reqa_fast))

theorem driver_eq (T : Family) (N M d w D B a : ℕ) :
    driver T (request N M d w D B a) =
      wrap M d a (rotor a (shift D B) (T (address N M d w D B a))) := by
  simp only [driver,reqN_request,reqM_request,reqd_request,reqw_request,
    reqD_request,reqa_request,reqb_request]

def driverCost (M N a b : ℕ) := a + M*N^4 + b + (a + M*N^4)

theorem driver_charge (hi : Installed V lib N M D G R δ)
    (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : 1 ≤ d) (hj : d ≤ D) (hd' : Nat.clog 2 d ≤ N^2)
    {l : List ℕ} (h : Trace V lib N M d D b H (T (address N M d w D B a)) l) :
    let c := driver T (request N M d w D B a)
    Calls V lib N M d D G (driverCost M N a b) δ c ∧
      Trace V lib N M d D (driverCost M N a b) H c l ∧
      Trace V lib N M d D (driverCost M N a b) H (Slot.undoCall c) l.reverse := by
  rw [driver_eq]
  have hs := wrap_cost hm hn hd' le_rfl (rotor_trace h a (shift D B)) a
  exact ⟨eq61 hi hd hj hs,hs,hs.dagger⟩

theorem charge_bound (hm : 1 ≤ M) (hn : 4 ≤ N) (ht : 4 ≤ t) (ha : a ≤ N^t) :
    driverCost M N a (M*N^t) ≤ M*N^(t+2) := by
  have h₁ := ha.trans (Nat.le_mul_of_pos_left _ hm)
  have h₂ := Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega : 0 < N) ht)
  have h₃ := Nat.mul_le_mul_left (M*N^t) (Nat.pow_le_pow_left hn 2)
  rw [pow_add,← mul_assoc]
  unfold driverCost
  norm_num at h₃
  omega

theorem reverse_step {c : Σ n, Circuit n} {n : ℕ} {u v : Space n}
    (h : step c u v ε) : step c u v ε ∧ step (Slot.undoCall c) v u ε := by
  refine ⟨h,?_⟩
  obtain ⟨hw,hf⟩ := h
  exact ⟨hw,(inverse c.2 (ReachPad hw u) (ReachPad hw v)).trans_le hf⟩

theorem driver_run (hB : 0 < B) (ht : Function.Injective τ)
    (hm : ∀ j, magnitude τ j ≤ 1) (hc : ∀ j, (D:ℝ)*magnitude τ j ≤ B)
    (hd : 1 ≤ d) (x : Raw J M d) (hx : ‖ordered τ hd x (fun _ => 0)‖ ≤ 1)
    (hs : ∀ ρ : J → Bits a, Function.Injective ρ → (∀ j, |clock ρ j| ≤ 1) →
      ‖register ρ hd x (fun _ => 0)‖ ≤ 1 →
      step (T (address N M d w D B a)) (register ρ hd x (fun _ => 0))
        (register ρ hd x (fun j => -((1:ℝ)/denominator D B) * clock ρ j)) ε) :
    let c := driver T (request N M d w D B a)
    let u := ordered τ hd x (fun _ => 0)
    let v := ordered τ hd x (fun j => -magnitude τ j)
    step c u v ε ∧ step (Slot.undoCall c) v u ε := by
  simp only [driver_eq]
  let ρ := fun j => τ j ∘ spin a (shift D B)
  obtain ⟨hr,hu⟩ := encoding hB ht hm hc
  have hρ : ∀ j, |clock ρ j| ≤ 1 := by
    intro j
    change |magnitude ρ j| ≤ 1
    rw [abs_of_nonneg (magnitude_pos ρ j)]
    exact (hu j).1
  have he := hs ρ hr hρ ((spin_norm τ hd x (fun _ => 0) (shift D B)).trans_le hx)
  have hh : (fun j => -((1:ℝ)/denominator D B) * clock ρ j) = fun j => -magnitude τ j := by
    rw [time_eq]
    exact funext fun j => (hu j).2
  rw [hh] at he
  exact reverse_step (arrange (ε:=ε) (v:=T (address N M d w D B a)) τ hd x
    (fun _ => 0) (fun j => -magnitude τ j) (shift D B) he)

end FourierSchur.MainPhysical.Digital

end
end

-- Row Recursion Print Planes Sweep
section

/-! A complete traversal of the physical list at a single accelerated
time slice. Every label uses the same gate address. Only the stored
vector needs to have norm at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLedger (err)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus.Schedule (Timing lanes)
open scoped Classical

variable [Timing] {X J : Type} {a N M d D w s l h₀ r A B : ℕ}
  {U : Family} {τ : J → Bits a} {ε : ℝ}

theorem scaled_trace_norm {u : ℕ → ℕ → ℝ} {f : ℕ → FullFamily M d X}
    (h : ScaledTrace a N M d D w r u f)
    {t : ℕ} (ht : t ≤ iterations N Timing.power * lanes M d) (k : Positive M) (x : X) :
    ‖f t k x‖ = ‖f 0 k x‖ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : 0 < lanes M d := (size_pos M d).trans_eq (size_eq M d)
    have hc : t / lanes M d < iterations N Timing.power := (Nat.div_lt_iff_lt_mul hn).mpr ht
    have hs := (h _ hc ⟨t % lanes M d,Nat.mod_lt _ hn⟩ k).norm x
    have he : t / lanes M d * lanes M d + t % lanes M d = t := by
      rw [Nat.mul_comm,Nat.div_add_mod]
    dsimp only at hs
    rw [he] at hs
    exact hs.trans (ih (by omega))

variable [Fintype J] {x y : J → FullFamily M d X} {u : ℕ → ℕ → ℕ → ℝ}

theorem scaled_sweep (ht : Function.Injective τ) (hd : 2 ≤ d) (z : J → X → ℂ) (v : J → X)
    (hw : a + Order.compactSize M d ≤ M*N^s+1)
    (hx : ‖plane τ (by omega : 1 ≤ d) z x v‖ ≤ 1)
    (h : ScaledTrack τ N M d D w u x y)
    (hu : ScaledUnitStep (d:=d) τ U (request N M d w D A B) l h₀ N M w D s (by omega) ε u X) :
    step (sweep U Timing.power s (placeKey (request N M d w D A B) l h₀))
      (plane τ (by omega : 1 ≤ d) z x v) (plane τ (by omega) z y v)
      ((N:ℝ)^6*(iterations N Timing.power*(bandSize M d*ε) + err N (1+4))) := by
  let hd' : 1 ≤ d := by omega
  unfold ScaledTrack at h
  choose f g hf using h
  let row := fun r j => f j r
  let cell := fun r t j => g j r t
  have hsize : bandSize M d = lanes M d := size_eq M d
  have h₀' : row 0 = x := funext (fun j => (hf j).1)
  have h₁ : row (N^6) = y := funext (fun j => (hf j).2.1)
  have hrow (r : ℕ) (hr : r ≤ N^6) : ‖plane τ hd' z (row r) v‖ ≤ 1 := by
    induction r with
    | zero => rw [h₀']; exact hx
    | succ r ih =>
      exact (plane_norm_le ht hd z v (x:=row r) (y:=row (r+1))
        (fun j => ((hf j).2.2 r hr).2.2.2)).trans (ih (by omega))
  have first (r : ℕ) (hr : r < N^6) : cell r 0 = row r :=
    funext fun j => ((hf j).2.2 r hr).1
  have last (r : ℕ) (hr : r < N^6) :
      ‖plane τ hd' z (cell r (iterations N Timing.power*bandSize M d)) v -
        plane τ hd' z (row (r+1)) v‖ ≤ err N (1+4) := by
    rw [hsize]
    exact plane_relative ht hd z v (by unfold err; positivity) (hrow r hr.le)
      (fun j => ((hf j).2.2 r hr).2.2.1)
  have work (r : ℕ) (hr : r < N^6) (c : ℕ) (hc : c < iterations N Timing.power)
      (b : ℕ) (hb : b < bandSize M d) :
      let p := U (itemKey (request N M d w D A B) l h₀ r c b)
      p.1 ≤ M*N^s+1 ∧ step p (plane τ hd' z (cell r (c*bandSize M d+b)) v)
        (plane τ hd' z (cell r (c*bandSize M d+b+1)) v) ε := by
    rw [hsize] at hb ⊢
    have hp : c*lanes M d+b ≤ iterations N Timing.power*lanes M d := by
      have hq := Nat.mul_le_mul_right (lanes M d) hc
      rw [Nat.succ_mul] at hq
      omega
    refine hu r hr c hc ⟨b,hb⟩ (cell r (c*lanes M d+b)) (cell r (c*lanes M d+b+1))
      z v (fun j => ((hf j).2.2 r hr).2.1 c hc ⟨b,hb⟩) ?_
    refine (plane_norm_le ht hd z v (x:=row r) ?_).trans (hrow r hr.le)
    intro j k i
    exact (scaled_trace_norm ((hf j).2.2 r hr).2.1 hp k i).trans
      (congrArg (fun f => ‖f k i‖) ((hf j).2.2 r hr).1)
  have hs := slab_run (q:=request N M d w D A B) (i:=l) (j:=h₀)
    (U:=U) (times:=iterations N Timing.power) (groups:=bandSize M d) (rows:=N^6)
    (δ:=err N (1+4)) (ε:=ε) (fun r => plane τ hd' z (row r) v)
    (fun r t => plane τ hd' z (cell r t) v) hw
    (fun r hr => congrArg (fun y => plane τ hd' z y v) (first r hr)) last work
  rw [sweep_at]
  simpa only [h₀',h₁,Nat.cast_pow,add_comm (err N (1+4))] using hs

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Play
section

/-! The endpoint of the signed chronological program on every raw
column. The analytic defect is relative to the coefficient norm of
each length and label, so there is no loss from summing over labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model PrefixCoordinates QuerySegmentsTargets
open InteractionLayerLedger (output)
open MainPhysical.Digital (Raw)
open InteractionLayerGeneral (plane_relative)
open RetainedRegisters (amplitude)
open scoped Classical Matrix
variable {J : Type} [Fintype J] {M d a N : ℕ} [Nonempty (Fin d)] {τ : J → Bits a}

theorem play_error (ht : Function.Injective τ) (hN : 1 ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (q : Raw J M d) (f : J → ℝ) (hf : ∀ j, f j ∈ Set.Icc (-1:ℝ) 0)
    (hx : ‖register τ (by omega) q (fun _ => 0)‖ ≤ 1) :
    ‖play τ (by omega) q (fun j => phaseList N (f j)) -
      register τ (by omega) q f‖ ≤ Real.exp (-5*N) := by
  refine plane_relative (x:=original (X:=Unit) q (fun _ => 0))
    (y:=fun j => output (phaseList N (f j)) (original q (fun _ => 0) j))
    (z:=original q f) ht hd (fun j _ => q.1 j) (fun _ => ()) (Real.exp_pos _).le hx ?_
  intro j k i
  have hk : (k.val.val:ℝ) ≤ Real.exp N :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ k.val.isLt)).trans hm
  have he := phaseList_accurate hN hk hd' (hf j) (q.2 k j)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  change _ ≤ (Real.exp (-5*N) * ‖data (fun _ => 0) (q.2 k) j‖)^2
  rw [mul_pow,amplitude (q.2 k) (fun _ => 0) j]
  refine le_trans (le_of_eq ?_) he
  rw [EuclideanSpace.norm_sq_eq]
  refine Fintype.sum_equiv (β k.val.val d) _ _ (fun u => ?_)
  rw [PiLp.sub_apply,output,original,original,op_data,data_apply,Pi.sub_apply] <;> rfl

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Trace
section

/-! Integration of the signed visit loop. The upper bound is for the
actual tape at the public key, including each cleanup and adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open QueryPhysical (Library)
open RegisterBus.Schedule (Timing least)
open InteractionLayerGeneral (TurnLayout CutLayout Bill Calls amount)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
    {N M d w D α β G R t a : ℕ}

structure Config (V B : Family) (lib : Library)
    (N M d w D α β G R t a : ℕ) (δ : ℝ) : Prop where
  installed : Installed V lib N M D G R δ
  size : G ≤ N^t
  exponent : 11 ≤ t
  clock : least ≤ N
  bits : Slot.bits 1 ≤ N
  length : a ≤ N^t
  labels : 2 ≤ d
  sites : M ≤ D^2
  width : w ≤ D
  letters : d ≤ D
  sites_bound : (M:ℝ) ≤ Real.exp N
  cap_bound : (D:ℝ) ≤ Real.exp N
  visits : phaseCeiling ≤ N
  budget : precision Timing.power t ≤ N
  tables : ∀ i j r c k, boundedAt B (itemKey (request N M d w D α β) i j r c k) (M*N^t)
  turns : TurnLayout B N N M d w D α β (Nat.le_trans (by decide) labels)
  cuts : CutLayout B N N M d w D α β (Nat.le_trans (by decide) labels)

namespace Config

variable (h : Config V B lib N M d w D α β G R t a δ)
include h

theorem hd : 1 ≤ d := Nat.le_trans (by decide) h.labels

theorem hm : 0 < M := (h.installed.2.2.1 d h.hd h.letters).sites

theorem hn : 4 ≤ N := (QueryPulseThreshold.base h.installed.1).1

theorem bound : (d:ℝ) ≤ Real.exp N := (Nat.cast_le.mpr h.letters).trans h.cap_bound

theorem width_in (i j r c k : ℕ) (u : ℕ → ℝ) :
    let z := itemKey (request N M d w D α β) i j r c k
    (item V B u t a z).1 ≤ M*N^Planes.exponent t+1 ∧
    ∃ l, Trace V lib N M d D (M*N^Planes.exponent t) (cap M D N (Planes.exponent t))
      (item V B u t a z) l := by
  intro z
  have hl := full_trace (u:=u) h.installed h.exponent h.bits h.hm h.sites_bound h.hd
    h.letters h.bound h.size h.length (h.tables i j r c k)
  exact ⟨hl.choose_spec.1.trans (Nat.le_succ _),hl⟩

theorem room : a + Order.compactSize M d ≤ M*N^Planes.exponent t+1 := by
  have h₁ := (QueryPulseThreshold.digits h.installed.1
    (by simpa using h.bound : (d:ℝ) ≤ Real.exp (1*N))).1
  have hn := h.hn
  have he := h.exponent
  have h₂ := (Order.gather_right M d).trans (Order.gather_bound h.hm hn
    (by omega : Nat.clog 2 d ≤ N^2) (by omega : 4 ≤ t)).1
  have h₃ := h.length.trans (Nat.le_mul_of_pos_left (N^t) h.hm)
  have h₄ := lift_bound (M:=M) (by omega : 0 < N) (by unfold Planes.exponent; omega : t+1 ≤ Planes.exponent t)
  rw [pow_succ,← mul_assoc] at h₄
  have ht := Nat.mul_le_mul_left (M*N^t) (by omega : 2 ≤ N)
  omega

theorem billed (u : ℕ → ℝ) :
    Bill V (item V B u t a) lib N Timing.power N M d w D α β (Planes.exponent t)
      (M*N^Planes.exponent t) (cap M D N (Planes.exponent t)) :=
  fun i j r _ c _ k _ => h.width_in i j r c k u

theorem digital_trace (u : ℕ → ℝ) :
    let q := Nat.pair (request N M d w D α β) a
    let y := amount Timing.power (Planes.exponent t)
    let v := digital V B u t Timing.power (Planes.exponent t) q
    Calls V lib N M d D G (M*N^y) δ v ∧
      ∃ l, Trace V lib N M d D (M*N^y) (cap M D N y) v l := by
  dsimp only
  rw [digital_pair]
  obtain ⟨l,hl⟩ := InteractionLayerGeneral.bill_script (h.billed u)
  have ha := InteractionLayerGeneral.amount_bound h.clock h.hm h.sites_bound h.bound
    h.visits (Planes.exponent t)
  have hv := hl.mono ha (CircuitPrinter.cap_bound h.hn
    (by unfold amount; omega : Planes.exponent t ≤ amount Timing.power (Planes.exponent t)))
  exact ⟨InteractionLayerGeneral.eq61 h.installed h.hd h.letters hv,l,hv⟩

end Config

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Device
section

/-! Both signed phase sweeps and the middle pulse are taken from the
same item address, with the same retained tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (registerWidth)
open InteractionLayerLedger.Comb (enumerate)
open RegisterBus (Fired itemPhase changed)
open RegisterBus.Clock (header)
open scoped Classical

variable (L : ℕ) {N M d w D m t G R : ℕ} {V : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X} {en : ℕ → Bool}

theorem turn_phase (hm : 0 < M) (hd : 1 ≤ d) (N w D a b i j r c : ℕ)
    (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M)) (back : Bool)
    (en : ℕ → Bool) (τ : ℝ) (α : X → ℂ) (x : FullFamily M d X) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    PortAction (itemPhase (registerWidth L) back z).2
      (turnBus (L*N) en τ hd α x) (turnBus (L*N) en τ hd α x) 0 := by
  intro s z
  have he := RegisterBus.itemPhase_eq (registerWidth L) back N M d w D a b i j r c s hm
  simp only [s,Prepare.Wide.width_item,RegisterBus.index_turn] at he
  rw [he]
  exact RegisterBus.idle_action hm hd (arms M 0 (fun _ => false))
    (headTag (L*N) en τ) back x α

theorem cut_phase (hm : 0 < M) (hd : 2 ≤ d) (N w D a b i j r c : ℕ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3) (back : Bool)
    (en : ℕ → Bool) (τ : ℝ) {rs : InteractionLayerLink.Strips M d}
    (ha : Panel.Assigned rs en l.val) (α : X → ℂ) (x : FullFamily M d X) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    PortAction (itemPhase (registerWidth L) back z).2
      (cutBus (L*N) l.val en τ (by omega : 1 ≤ d) α x)
      (cutBus (L*N) l.val en τ (by omega) α (changed rs p back x)) 0 := by
  intro s z
  have he := RegisterBus.itemPhase_eq (registerWidth L) back N M d w D a b i j r c s hm
  simp only [s,Prepare.Wide.width_item,RegisterBus.index_cut,(cut_eq g l p).2.2.2] at he
  rw [he]
  exact ha.ports hm hd (headTag (L*N) en τ) p back x α

variable {P : ℕ}

theorem largePulse_eq (V : Family) (t : ℕ) (n : ℕ → ℕ)
    (P N M d w D a b i j r c k : ℕ) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k
    largePulse V P t n z =
      Slot.depthGrid V t (multiplier P*N) D M d (depth M d k) (n z) := by
  simp only [largePulse,itemDepth,bandAt_itemKey,requestAt_itemKey,slow,reqN_request,
    reqM_request,reqd_request,reqw_request,reqD_request,reqa_request,reqb_request,
    Slot.pulsePrinter_eq _ _ _ _ _ _ _ _ _ _ _ hM]

theorem turn_device (hi : Installed V lib (multiplier P*N) M D G R δ) (hg : G ≤ (multiplier P*N)^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    {g : Fin (bandCount M)} {side : Bool} {e l : Fin (bandCount M)}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (side,e,l)) (en k.val.val) τ (x k) (y k)) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (largePulse V P t (retainAt (registerWidth (multiplier P))) z)
      (turnTarget (multiplier P*N) g.val e.val l.val side en τ hd α x)
      (turnTarget (multiplier P*N) g.val e.val l.val side en τ hd α y)
      (QueryPhysical.accuracy (Slot.bits (multiplier P*N)) M d D δ) := by
  have hm := (hi.2.2.1 d hd hj).sites
  have he := turn_eq (d:=d) g side e l
  simp only [largePulse_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,retainAt,retain,
    Prepare.Wide.width_item,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request,
    he.1,if_true,he.2.1]
  exact turn_pulse hi hg hd hj hw h (keep (multiplier P*N) 0 (fun _ => false) en τ) α

theorem cut_device (hi : Installed V lib (multiplier P*N) M D G R δ) (hg : G ≤ (multiplier P*N)^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (hk : l.val % Nat.clog 2 d ≤ Nat.clog 2 d)
    {rs : InteractionLayerLink.Strips M d} (ha : Panel.Assigned rs en l.val)
    (hb : ∀ k, InteractionLayerLink.Branch D w p (rs k)
      (if en k.val.val then -τ else 0) (x k) (y k)) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (largePulse V P t (retainAt (registerWidth (multiplier P))) z)
      (cutPacked (multiplier P*N) l.val en τ hd hk rs α (changed rs p true x))
      (cutPacked (multiplier P*N) l.val en τ hd hk rs α (changed rs p true y))
      (QueryPhysical.accuracy (Slot.bits (multiplier P*N)) M d D δ) := by
  have hm := (hi.2.2.1 d hd hj).sites
  have he := cut_eq g l p
  simp only [largePulse_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,retainAt,retain,
    Prepare.Wide.width_item,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request,
    he.1,Bool.false_eq_true,if_false,he.2.2.2]
  exact retag_pulse hi hg hd hj hw hk ha.depth hb (keep (multiplier P*N) (l.val/Nat.clog 2 d) en en τ) α
    (RegisterLoading.retag _ M d)

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Interaction Layer General Transmit
section

/-! Decode the actual padded clock address into the length, time,
enable and arm bits consumed at the two loaded ports. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (least active rowClock width)
open InteractionLayerLedger.Comb (enumerate)
open scoped Classical

open RegisterBus.Schedule (Timing)
variable [Timing] (L : ℕ) {M d N : ℕ} {X : Type}

attribute [local irreducible] RegisterBus.Schedule.active RegisterBus.Schedule.rowClock
  RegisterBus.Schedule.table RegisterBus.Schedule.limit Prepare.alphabet RegisterBus.Schedule.width

theorem prepare (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c s : ℕ) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    PortAction (Prepare.Wide.ready L u z).2 (packed hd α x)
      (bus (L*N) (cell M d s / Nat.clog 2 d) (if isTurn M d s then fun _ => false else en)
        en τ hd α x) 0 := by
  let q := request N M d w D a b
  let z := itemKey q i j r c s
  have hp := Prepare.Wide.ready_action (X:=X) L u z (by simpa only [z,q,Prepare.limit_item] using hM)
  unfold Prepare.Wide.presented at hp
  dsimp only [z,q] at hp
  rw [Prepare.limit_item,Prepare.alphabet_item,Prepare.path_item,Prepare.Wide.width_item,
    Prepare.Wide.mask_item M d w D a b i j r c s hN] at hp
  have he := hp hd α x
  simp only [RegisterBus.Schedule.device_item L u hN] at he
  exact he

theorem prep_turn (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M))
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.Wide.ready L u z).2 (packed hd α x)
      (turnBus (L*N) (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by
  let s := (enumerate M d (g,.inl (side,e,l))).val
  have ht := (turn_eq (d:=d) g side e l).1
  have hc : cell M d s = 0 := by
    have h : code M d s < turns M := of_decide_eq_true ht
    simp only [cell,Nat.sub_eq_zero_of_le h.le,Nat.zero_div]
  have hp  := prepare L u hN hM hd w D a b i j r c s α x
  simp only [hc,Nat.zero_div,show isTurn M d s = true from ht,if_true] at hp
  exact hp

theorem prep_cut (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.Wide.ready L u z).2 (packed hd α x)
      (cutBus (L*N) l.val (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by
  have hp  := prepare L u hN hM hd w D a b i j r c (enumerate M d (g,.inr (l,p))).val α x
  simp only [(cut_eq g l p).1,(cut_eq g l p).2.1,Bool.false_eq_true,if_false] at hp
  exact hp

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Retained Registers Adapter
section

/-! The concrete output fields after one indexed, bit-controlled load. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RetainedRegisters.Address
open Model InteractionLayerNext CircuitPrinter
open RegisterBus.Schedule
open NandCompiler (join zeros)
open InteractionLayerShare (Positive FullFamily collect)
open Selection (line row adapter)
variable [Timing] {q i t : ℕ} {X : Type}

def presented (q i : ℕ) (s : Bool) (u : ℕ → ℝ) (hd : 1 ≤ Prepare.alphabet q)
    (b : X → ℂ) (x : FullFamily (limit q) (Prepare.alphabet q) X) :=
  collect b (RegisterBus.packed hd
    (fun l => Panel.value (limit q) (Prepare.path q) (mask q) l.val.val)
    (fun z => header u q i s z.2.val) x)

theorem header_zero (u : ℕ → ℝ) (q i : ℕ) (s : Bool) :
    header u q i s 0 = zeros (width q) := by
  cases s <;> simp only [header,Fin.val_zero,enabled_zero,Bool.false_eq_true,if_false,
    if_true,pair_zero,InteractionLayerLayout.code_zero,FlagFourier.join_zero] <;> rfl

theorem adapter_eq (q : ℕ) (hm : 0 < limit q) (T Z : RegisterBus.Clock.Plan) :
    panel q T Z = adapter (limit q) (Prepare.alphabet q) (Prepare.path q)
      (width q) (mask q) T Z := by
  have h : 1 ≤ Nat.clog 2 (limit q + 1) := by
    have he := Nat.le_pow_clog (by decide : 1 < 2) (limit q + 1)
    by_contra! hr
    rw [show Nat.clog 2 (limit q + 1) = 0 by omega,pow_zero] at he
    omega
  rw [panel,Prepare.headSize,max_eq_right h]
  rfl

theorem action (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t) (s : Bool)
    (hm : 0 < limit q) (hd : 1 ≤ Prepare.alphabet q)
    (b : X → ℂ) (x : FullFamily (limit q) (Prepare.alphabet q) X) :
    PortAction (physical t u (Nat.pair q i)).2
      (fun z => line (limit q) (Prepare.alphabet q) s (InteractionLayerGeneral.packed hd b x z))
      (fun z => RectShift.front (fun _ : Fin 1 => s) (presented q i s u hd b x z)) 0 := by
  let T := activeRows t u (larger (Nat.pair q i))
  let Z := idleRows (larger (Nat.pair q i))
  have hrow (k : Fin (limit q+1)) : row T Z s k.val (width q) = header u q i s k :=
    select u hi s k
  have ht : row T Z s 0 (width q) = zeros (width q) :=
    (hrow 0).trans (header_zero u q i s)
  have he : mask q 0 = false := by simp [mask,enabled_zero]
  rw [loaded,adapter_eq q hm]
  have hp := Selection.prepare (D:=Prepare.path q) s hd b x ht he
  simp only [hrow] at hp
  exact hp

end FourierSchur.RetainedRegisters.Address

end
end

-- Interaction Layer General Issued
section

/-! The phase query positions used by the nominal device (time degree
ten). Only the unflagged physical item requires a local calculation.
The width of each such item is taken from its own occurrence bill. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerLedger (wave)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus (Fired)
open RegisterBus.Schedule (lanes active prec Track)
open scoped Classical

variable {V U : Family} {N M d w D a b t K s G R : ℕ} {lib : Library} {δ : ℝ}

def Firing (U : Family) (N M d w D a b : ℕ) (δ : ℝ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  ∀ i j, j < pLevel N →
    let z := nodeAngle N a b i j
    (-1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^10) →
    ∃ u : ℕ → ℕ → ℕ → ℝ,
      (∀ x : FullFamily M d (UnitInput M d w), (∀ k t, QueryNarrow.Supported w (x k t)) →
        Track N M d D w (-(D:ℝ)*z) u x (advance z x)) ∧
      ∀ r < N^6, ∀ c < ticks N, ∀ l : Fin (lanes M d),
        ∀ x y : FullFamily M d (UnitInput M d w), ∀ α : UnitInput M d w → ℂ,
        (∀ k, Fired D w (prec N) ((enumerate M d).symm l)
          (active N M d r c l.val k.val.val) (u r c l.val) (x k) (y k)) →
        (∀ i, ‖wave hd α x i‖ ≤ 1) →
        ∀ t, step (U (itemKey (request N M d w D a b) i j r c l.val))
          (packed hd α x t) (packed hd α y t) (slotError N M d D δ)

theorem visits_of_firing [Nonempty (Fin d)] (hi : Installed V lib N M D G R δ)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : 2 ≤ d) (hj : d ≤ D)
    (hD : (D:ℝ) ≤ Real.exp N) (hs : 4 ≤ s)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^10)
    (hb : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hf : Firing U N M d w D a b δ (by omega)) :
    Visits U N M d w D a b s (by omega) := by
  have hN := (QueryPulseThreshold.base hi.1).1
  have he := (Nat.cast_le.mpr hj).trans hD
  have hM := (hi.2.2.1 d (by omega) hj).sites
  have hw := (QueryPulseThreshold.digits hi.1 (by simpa using he : (d:ℝ) ≤ Real.exp (1*N))).1
  have hc : Nat.clog 2 d ≤ N^2 := by omega
  have hsize := (Order.gather_right M d).trans ((Order.gather_bound hM hN hc hs).1.trans
    (Nat.le_succ _))
  have grid : Grid U N N M d w D a b 10 s δ (by omega) := by
    intro i j hj z hz x α hx hn
    obtain ⟨u,ht,hu⟩ := hf i j hj hz
    apply execute_track hd α hn (ht x hx)
    intro r hr c hc l y y' β hy hβ
    exact ⟨(hb i j r hr c hc l.val (l.isLt.trans_eq (size_eq M d).symm)).1,
      hu r hr c hc l y y' β hy hβ⟩
  exact visits (by omega) hd hh
    (unsigned hd hi.1 (.inl ⟨rfl,rfl⟩) hm he (by omega) hi.2.1 hsize grid)

def Raw (V U : Family) (t K s : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ → 0 < a → ∀ hd : 2 ≤ d,
    ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s) ∧
    Firing U N M d w D a b δ (by omega)

theorem steps (hs : 4 ≤ s) (h : Raw V U t K s) :
    MainPhysical.steps V U t K s := by
  intro N hn M d w D a b inst lib G R δ θ c hv hb hb' hg hi ha hd
  obtain ⟨ht,hf⟩ := h N hn M d w D a b lib G R δ hv hb hb' hg hi ha hd
  obtain ⟨_,_,hm,_,_,_,_,_,hj,hD,hh⟩ := hv
  exact ⟨ht,visits_of_firing hi hm hd hj hD hs hh ht hf⟩

theorem issued (hu : Printed U) (hs : 4 ≤ s) (h : Raw V U t K s) :
    let T := printedLayer U s
    let B := max K phaseCeiling
    Printed T ∧ MainPhysical.Ordered V T t B (rank s) ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
    Layer61 V (MainPhysical.interpret T) t B (rank s) ∧
    Rows52 V (MainPhysical.interpret T) t B (rank s) ∧
    ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
      (MainPhysical.interpret T q).2.length = (T q).2.length :=
  MainPhysical.output hu hs (steps hs h)

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Turn TM
section

/-! Binary access to the generated row-major turn bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits

variable {n z M N K p d : ℕ → ℕ} {A Y : ℕ → DataBank} {T : ℕ → ℕ → ℕ}

theorem precision_fast (hp : Fast p) : Fast (fun i => 2*p i+4) :=
  nplus (nprod (fast_const 2) hp) (fast_const 4)

theorem turnWidth_fast (hp : Fast p) (hk : Fast K) (hd : Fast d) :
    Fast (fun q => InteractionLayerNext.Slot.width (p q) (K q) (d q)) :=
  span_fast (precision_fast hp) (nprod (nplus hk hk) (fast_const 1))
    (nprod (nplus hk hk) (clog_fast.comp hd))

theorem turnCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hp : Fast p) (hd : Fast d) :
    Fast (fun i => turnCount (M i) (N i) (K i) (p i) (d i)) :=
  nplus (bookCount_fast hm hn (precision_fast hp)) (shelfCount_fast hm hn hk (clog_fast.comp hd))

theorem turnRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hp : Fast p) (hd : Fast d) (ha : BinaryBank A) (ht : TableBits T)
    (hy : BinaryBank Y) : TableRows (fun i =>
      turnRows (n i) (z i) (M i) (N i) (K i) (p i) (d i) (A i) (T i) (Y i)) := by
  have hb := precision_fast hp
  have he := bookCount_fast hm hn hb
  intro i hi
  exact concat_fast he (bookRows_fast hu hz hm hn hk hb ha (Y:=fun q _ => T q) (fun {_} _ => ht))
    (shelfRows_fast (nplus hu he) hz hm hn hk (clog_fast.comp hd) ha hy) hi

theorem turnCell_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hp : Fast p) (hd : Fast d) : BinaryBank (fun i =>
      turnCell (n i) (z i) (M i) (N i) (K i) (p i) (d i)) := by
  have hb := precision_fast hp
  have he := nplus hu (bookCount_fast hm hn hb)
  let e := fun q => n q + bookCount (M q) (N q) (2*p q+4)
  let f := fun q => shelfFlag (e q) (M q) (N q) (K q) (Nat.clog 2 (d q))
  let g := fun q => shelfWord (e q) (M q) (N q) (K q) (Nat.clog 2 (d q))
  have hw := clog_fast.comp hd
  have hf (c : Bool) : TableBits (fun q => f q c) :=
    shelfFlag_fast he hm hn hk hw (fast_const c)
  have hg (c : Bool) : BinaryBank (fun q => g q c) :=
    shelfWord_fast he hm hn hk hw (fast_const c)
  have hl : TableBits (fun i _ => z i) := fun {_} _ => hz
  intro i hi j hj
  exact joinAt_fast (nplus hb (nplus (fast_const 1) (nprod (nplus hk hk) (fast_const 1))))
    (joinAt_fast hb (beyond_fast (fast_const 1) (bookCell_fast hu hm hn hb hi))
      (joinAt_fast (fast_const 1) hl (maskPort_fast (F:=f) hi hk hf)))
    (digitPort_fast (D:=g) hi hk hw hg) hj

end FourierSchur.RegisterLoading

end
end

-- Main Physical Empty
section

/-! The retained digit field is an input, including when the payload is empty.
There are no device calls and no work gates in this branch. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters EffectiveLibraryBits
open CircuitPrinter (step Family)
open CircuitPrinter.Planes (original)
open InteractionLayerGeneral (Calls)
open QueryPhysical (Library)
open SmallUniform (nplus nprod)
open EffectiveLibraryBinary (nat_eq)
variable {N M d w D B a G b : ℕ} {T V : Family}
  {H δ ε : ℝ} {lib : Library} {J : Type} [Fintype J] {τ : J → Bits a}

def rest (M d a : ℕ) : Σ n, Circuit n := ⟨a + Order.pairSize M d,[]⟩

def resting (q : ℕ) := rest (reqM q) (reqd q) (reqb q)

theorem resting_printed : Printed resting := by
  have hh := RowHalvingPrint.small_clog.binary.comp (nplus reqM_fast (fast_const 1))
  have hr := nprod reqM_fast (RowHalvingPrint.small_clog.binary.comp reqd_fast)
  have hw := nplus hh hr
  have h : Fast (fun q => (resting q).1) := nplus reqb_fast (nplus hw hw)
  exact ⟨h,print_nil h,print_nil h⟩

def exceptional (q : ℕ) := decide (reqM q = 0) || decide (reqd q = 1)
def complete (T : Family) := pick exceptional resting T

theorem complete_printed (ht : Printed T) : Printed (complete T) :=
  pick_printed ((nat_eq.comp (reqM_fast.pair (fast_const 0))).or
    (nat_eq.comp (reqd_fast.pair (fast_const 1)))) resting_printed ht

theorem complete_key (T : Family) (N M d w D B a : ℕ) :
    complete T (request N M d w D B a) =
      if M = 0 ∨ d = 1 then rest M d a else T (request N M d w D B a) := by
  simp [complete,pick,exceptional,resting]

theorem original_idle (h : M = 0 ∨ d = 1) (x : Raw J M d) (f : J → ℝ) (j : J) :
    original (X:=Unit) x f j = original x (fun _ => 0) j := by
  rcases h with rfl|rfl
  · funext k
    have := k.val.isLt
    have := k.property
    omega
  · funext k i
    unfold original QuerySegmentsTargets.data
    simp only [mono_letter k.val.val (f j)]

theorem ordered_idle (h : M = 0 ∨ d = 1) (τ : J → Bits a) (hd : 1 ≤ d)
    (x : Raw J M d) (f : J → ℝ) :
    ordered τ hd x f = ordered τ hd x (fun _ => 0) := by
  have hw : weights x f = weights x (fun _ => 0) := by
    funext i j
    rw [weights,weights,original_idle h x f j]
  rw [ordered,ordered,hw]

theorem rest_calls (M d a : ℕ) :
    Calls V lib N M d D G b δ (rest M d a) :=
  ⟨0,Nat.zero_le _,[],by simp,by simp,by simp,.gates [],.gates [],by simp⟩

theorem rest_step (he : 0 ≤ ε) (x : Space (a + Order.pairSize M d)) :
    step (rest M d a) x x ε := by
  refine ⟨le_rfl,?_⟩
  change ‖ReachPad (le_refl _) x - ReachPad (le_refl _) x‖ ≤ ε
  rwa [sub_self,norm_zero]

end FourierSchur.MainPhysical.Digital

end
end

-- Retained Registers Tick
section

/-! The two alphabet cases see the same selected, signed pulse value. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing least active rowClock width node_active)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerGeneral (packed turnBus cutBus)
open Address (mask header physical presented)
open scoped Classical
variable [Timing] {M d N t l : ℕ} {X : Type}

def source (s : Bool) (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) :=
  fun z => line M d s (packed hd a x z)

def target {m : ℕ} (s : Bool) (x : X → Space m) :=
  fun z => RectShift.front (fun _ : Fin 1 => s) (x z)

theorem metadata (M d w D a b i j r c s : ℕ) (hN : least ≤ N) :
    mask (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then (fun _ => false) else active N M d r c s := by
  funext k
  by_cases h : isTurn M d s = true <;>
    simp only [mask,Prepare.limit_item,Prepare.alphabet_item,bandAt_itemKey,h,
      node_active hN,if_true,if_false,Bool.false_eq_true]

theorem stamp (u : ℕ → ℝ) (b : Bool) (q i : ℕ) (k : Fin (RegisterBus.Schedule.limit q+1)) :
    header u q i b k = NandCompiler.join (BitCircuit.code k)
      (RegisterBus.Clock.pair (RegisterBus.Schedule.digits q) (RegisterBus.Schedule.enabled q k.val)
        (if RegisterBus.Schedule.enabled q k.val then delay b i (u (CircuitPrinter.extend q)) else 0)) := by
  unfold header delay
  cases b <;> simp

attribute [local irreducible] Address.physical RegisterBus.Schedule.active
  RegisterBus.Schedule.limit Prepare.alphabet Address.mask delay

theorem prepare_bit (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c s : ℕ) (β : Bool) (hl : l ≤ N^t)
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := delay β l (rowClock u q i j r c s)
    PortAction (Address.physical t u (Nat.pair z l)).2 (source β hd α x)
      (target β (InteractionLayerGeneral.bus N (cell M d s / Nat.clog 2 d)
        (if isTurn M d s then fun _ => false else en) en τ hd α x)) 0 := by
  let q := request N M d w D a b
  let z := itemKey q i j r c s
  have ht : l ≤ CircuitPrinter.work z ^ t := by simpa only [CircuitPrinter.work,z,q,requestAt_itemKey,reqN_request] using hl
  have hp := Address.action (X:=X) (q:=z) (t:=t) (i:=l) u ht β (by simpa only [z,q,Prepare.limit_item] using hM)
  unfold Address.presented at hp
  dsimp only [z,q] at hp
  simp only [stamp] at hp
  rw [Prepare.limit_item,Prepare.alphabet_item,Prepare.path_item,metadata M d w D a b i j r c s hN] at hp
  unfold RegisterBus.Schedule.digits at hp
  rw [requestAt_itemKey,reqN_request] at hp
  simp only [node_active hN] at hp
  exact hp hd α x

variable {l' : ℕ}

theorem prep_turn_bit (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M))
    (β : Bool) (hl : l' ≤ N^t) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    PortAction (Address.physical t u (Nat.pair z l')).2 (source β hd α x)
      (target β (turnBus N (active N M d r c s) (delay β l' (rowClock u q i j r c s)) hd α x)) 0 := by
  let s := (enumerate M d (g,.inl (side,e,l))).val
  have ht := (turn_eq (d:=d) g side e l).1
  have hc : cell M d s = 0 := by
    have h : code M d s < turns M := of_decide_eq_true ht
    simp only [cell,Nat.sub_eq_zero_of_le h.le,Nat.zero_div]
  have hp := prepare_bit u hN hM hd w D a b i j r c s β hl α x
  simp only [hc,Nat.zero_div,show isTurn M d s = true from ht,if_true] at hp
  exact hp

theorem prep_cut_bit (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (β : Bool) (hl : l' ≤ N^t) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    PortAction (Address.physical t u (Nat.pair z l')).2 (source β hd α x)
      (target β (cutBus N l.val (active N M d r c s) (delay β l' (rowClock u q i j r c s)) hd α x)) 0 := by
  have hp := prepare_bit u hN hM hd w D a b i j r c (enumerate M d (g,.inr (l,p))).val β hl α x
  simp only [(cut_eq g l p).1,(cut_eq g l p).2.1,Bool.false_eq_true,if_false] at hp
  exact hp

end FourierSchur.RetainedRegisters.Selection

end
end

-- Interaction Layer General Signal
section

/-! The clock words of the compiled feeder supply the mathematical
trajectory. Only one local use of the actual load/pulse/unload list
remains in the interface below. Neither trajectories nor interpolation
or composition estimates are inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerLedger (wave)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (FullFamily)
open RegisterBus (Fired)
open RegisterBus.Schedule (lanes active prec least Good rowClock)
open scoped Classical

variable {V U B : Family} {lib : Library} {N M d w D a b G R t K : ℕ}
  {δ : ℝ} {u : ℕ → ℝ}

def Signal (U : Family) (u : ℕ → ℝ) (N M d w D a b : ℕ) (δ : ℝ) (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  ∀ i j, j < pLevel N → ∀ r < N^6, ∀ c < ticks N, ∀ l : Fin (lanes M d),
    ∀ x y : FullFamily M d (UnitInput M d w), ∀ α : UnitInput M d w → ℂ,
      (∀ k, Fired D w (prec N) ((enumerate M d).symm l)
        (active N M d r c l.val k.val.val) (rowClock u q i j r c l.val) (x k) (y k)) →
      (∀ x₀, ‖wave hd α x x₀‖ ≤ 1) →
      ∀ x₀, step (U (itemKey q i j r c l.val)) (packed hd α x x₀) (packed hd α y x₀)
        (slotError N M d D δ)

theorem actual_clock [Nonempty (Fin d)] (hu : Good funded u) (hN : least ≤ N)
    (hd : 1 ≤ d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hab : a ≤ b) (hs : Signal U u N M d w D a b δ hd) : Firing U N M d w D a b δ hd := by
  intro i j hj z hz
  have ht := RegisterBus.Schedule.accurate (i:=i) (w:=w) (D:=D) (M:=M) (d:=d) hu hN hab hj
  exact ⟨rowClock u (request N M d w D a b) i j,
    RegisterBus.Schedule.track hN hd hdD hMD hw hM hD hz ht,hs i j hj⟩

def Load (V B : Family) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ → 0 < a → ∀ hd : 2 ≤ d,
    (∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) ∧
    ∀ u, Good funded u →
      Signal (CircuitPrinter.current V B u t) u N M d w D a b δ (by omega)

theorem clocked (ht : 10 ≤ t) (hu : Good funded u) (hl : Load V B t K) :
    Raw V (CircuitPrinter.current V B u t) t (max K (Slot.bits 1)) (t+17) := by
  intro N hn M d w D a b inst lib G R δ θ c hv hb hb' hg hi ha hd
  obtain ⟨hm,hp⟩ := max_le_iff.mp hn
  obtain ⟨hsize,hs⟩ := hl N hm M d w D a b lib G R δ hv hb hb' hg hi ha hd
  obtain ⟨_,hM,hm',_,hMD,_,hw,_,hj,hD,hlo,_⟩ := hv
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  change -1 ≤ -((a:ℝ)/b) at hlo
  have hab : a ≤ b := by
    have hz := (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mp
      (neg_le_neg_iff.mp hlo)
    rw [one_mul] at hz
    exact_mod_cast hz
  exact ⟨current_trace hi ht hp hM hm' (by omega) hj ((Nat.cast_le.mpr hj).trans hD) hg hsize,
    actual_clock hu hi.1 (by omega) hj hMD hw hm' hD hab (hs u hu)⟩

theorem generated (ht : 10 ≤ t) (hv : Printed V) (hb : Printed B) (hl : Load V B t K) :
    ∃ u, Good funded u ∧
    let T := printedLayer (CircuitPrinter.current V B u t) (t+17)
    let J := max (max K (Slot.bits 1)) phaseCeiling
    let e := rank (t+17)
    Printed T ∧ MainPhysical.Ordered V T t J e ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
    Layer61 V (MainPhysical.interpret T) t J e ∧
    Rows52 V (MainPhysical.interpret T) t J e ∧
    ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
      (MainPhysical.interpret T q).2.length = (T q).2.length := by
  obtain ⟨u,hu,hp⟩ := current_print hv hb t
  exact ⟨u,hu,issued hp (by omega : 4 ≤ t+17) (clocked ht hu hl)⟩

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Patch TM
section

/-! Binary wire access and charge for a bank of clock selectors and
letter masks, including the possibly truncated last bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterLoading
open A2TM EffectiveLibraryBits SmallUniform InteractionLayerWindow

theorem patch_rate {M N K : ℕ} (hn : N ≤ 4*M/K) (p j : ℕ) :
    patchCost p K j*N ≤ M*(4*(17+6*p)+16*(1+Nat.clog 2 j)) := by
  have hu := hn.trans (Nat.div_le_self _ _)
  have hk := (Nat.mul_le_mul_right K hn).trans (Nat.div_mul_le_self _ _)
  calc
    _ = (17+6*p)*N + 4*(1+Nat.clog 2 j)*(N*K) := by unfold patchCost count; ring
    _ ≤ (17+6*p)*(4*M) + 4*(1+Nat.clog 2 j)*(4*M) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hk)
    _ = _ := by ring

variable {n p K j : ℕ → ℕ} {H : ℕ → DataBank} {X Y : ℕ → ℕ → ℕ}
    {F : ℕ → Bool → ℕ → ℕ} {D : ℕ → Bool → DataBank}

theorem patchCost_fast (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => patchCost (p q) (K q) (j q)) :=
  nplus (fast_const 2) (nplus (fast_const 2)
    (nplus (nplus (fast_const 1) (nprod (fast_const 3) (precision_fast hp)))
      (nprod (fast_const 2) (nplus (nprod (nplus hk hk) (fast_const 1))
        (nprod (nplus hk hk) (clog_fast.comp hj))))))

theorem patchBank_fast (hn : Fast n) (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    BinaryBank (fun q => patchBank (n q) (p q) (K q) (j q)) := by
  intro i hi l hl
  exact bank_fast (nplus hn (nprod (patchCost_fast hp hk hj) hi)) (precision_fast hp)
    (nprod (nplus hk hk) (fast_const 1)) hl

theorem patchRows_fast (hn : Fast n) (hp : Fast p) (hk : Fast K) (hj : Fast j)
    (hh : BinaryBank H) (hx : TableBits X) (hy : TableBits Y)
    (hf : ∀ c, TableBits (fun q => F q c)) (hd : ∀ c, BinaryBank (fun q => D q c)) :
    TableRows (fun q => patchRows (n q) (p q) (K q) (j q) (H q) (X q) (Y q) (F q) (D q)) := by
  have ht := patchCost_fast hp hk hj
  intro i hi
  apply tile_fast ht hi
  intro r l hr hl
  have hz : TableBits (fun q => patchPorts (K q) (j q) (r q) (F q) (D q)) :=
    fun {_} hu => joinAt_fast (nprod (nplus hk hk) (fast_const 1))
      (maskPort_fast (F:=F) hr hk hf) (digitPort_fast (D:=D) hr hk (clog_fast.comp hj) hd) hu
  exact runRows_fast (nplus hn (nprod ht hr)) (precision_fast hp)
    (hh hr (fast_const 0)) (hh hr (fast_const 1)) (hh hr (fast_const 2)) hx hy hz hl

end FourierSchur.RegisterLoading

end
end

-- Register Loading Turn Rule
section

/-! A concrete physical wire rule for a whole dyadic turn bucket,
with the marked sites and time packed before the data and with no
extra parameter or history in its output coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RegisterLoading.Turn
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open QueryScan (Input marks len)
open InteractionLayerRoute (fullBits)
open InteractionLayerNext.Slot (payload)
open QueryCapacity (buckets)
open ElementaryFixed (W quant)
variable {S : Type} {a p b w d M K N : ℕ} {v : ℕ → Bool}

def header (M p : ℕ) := 2*p+4 + (2*M)*markWidth (2*M)
def start (M p d : ℕ) := header M p + (2*M)*Nat.clog 2 d
def finish (N K p d : ℕ) := N*InteractionLayerNext.Slot.width p K d
def steps (M N K p d : ℕ) := 2 + turnCount M N K p d

def rule (M N K p d : ℕ) : WireRule (start M p d) (finish N K p d) (steps M N K p d) :=
  let z := start M p d
  let A := wordAt (2*p+4) (markWidth (2*M))
  let Y := wordAt (header M p) (Nat.clog 2 d)
  have ha : Available (z+2) (2*M) (markWidth (2*M)) A :=
    raiseBank (wordAt_before _ _ _) (by unfold z start header; omega)
  have ht : Accepts (z+2) (2*p+4) id := (seq_safe _).weaken (by unfold z start header; omega)
  have hy : Available (z+2) (2*M) (Nat.clog 2 d) Y :=
    raiseBank (wordAt_before _ _ _) (Nat.le_add_right _ _)
  { rows := concatAt 2 firstPair (turnRows (z+2) z M N K p d A id Y)
    taps := interleave (InteractionLayerNext.Slot.width p K d) (turnCell (z+2) z M N K p d)
    live := concat_safe (firstPair_safe z) (turn_safe le_rfl ha ht hy N K)
    before := by
      rw [steps,← Nat.add_assoc]
      exact interleave_safe (turn_before le_rfl ha ht hy N K) }

def hot {n w : ℕ} (x : Fin n → Bits w) := (GridTensorCore.read (Hot.rows n w)).symm x

theorem hot_at {n : ℕ} {x : Fin n → Bits w} (h : AtBits v a (hot x)) (i : Fin n) :
    Reads v (wordAt a w i.val) (x i) := by
  intro j
  have hl : hot x (finProdFinEquiv (i,j)) = x i j :=
    congrFun (congrFun ((GridTensorCore.read (Hot.rows n w)).apply_symm_apply x) i) j
  refine Eq.trans ?_ hl
  have he := h (finProdFinEquiv (i,j))
  change v (a+(j.val+w*i.val)) = _ at he
  rw [Nat.add_comm j.val,← Nat.add_assoc] at he
  exact he

def data (q : Input (2*M) w) (t : W p) (x : Tableaux.Word (2*M) d) : Bits (start M p d) :=
  join (join (code t) (hot (fun i => code (marks q i)))) (hot (fun i => code (x i)))

def result (N K p : ℕ) (hd : 1 ≤ d) (q : Input (2*M) w) (t : ℝ) (e : Fin (2*M) ≃ S)
    (x : S → Fin d) : Bits (finish N K p d) :=
  hot (fun a : Fin N =>
    payload (fullBits p (fun _ => t) q e ⟨0,hd⟩ (fun _ => false) x) ⟨K,d,a.val⟩)

theorem rule_maps (q : Input (2*M) w) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (hk : K ∈ buckets M) (hn : N ≤ 4*M/K) (t : ℝ) (e : Fin (2*M) ≃ S)
    (x : S → Fin d) : (rule M N K p d).Maps (data q (quant p t) (x ∘ e))
      (result N K p hd q t e x) := by
  intro v hx hr
  obtain ⟨hl,hy⟩ := at_join.mp hx
  obtain ⟨ht,ha⟩ := at_join.mp hl
  rw [Nat.zero_add] at ha hy
  obtain ⟨hz,hc⟩ := concat_run hr
  have hd' := turn_run q hk (hn.trans (Nat.div_le_self _ _)) (quant p t) (x ∘ e)
    (firstPair_run hz) (hot_at ha) (reads_seq ht) (hot_at hy) hc
  refine hot_read (n:=N) (w:=InteractionLayerNext.Slot.width p K d)
    (A:=turnCell (start M p d+2) (start M p d) M N K p d)
    (x:=fun a : Fin N => payload (fullBits p (fun _ => t) q e ⟨0,hd⟩
      (fun _ => false) x) ⟨K,d,a.val⟩) ?_
  intro i
  rw [← turn_eq hd hq hk i (i.isLt.trans_le hn) t e x]
  exact hd' i

theorem steps_bound (hm : 0 < M) (hn : N ≤ 4*M/K) (p d : ℕ) :
    steps M N K p d ≤ 2+26*price M (extent M (2*p+4+Nat.clog 2 d)) := by
  have he := hn.trans (Nat.div_le_self _ _)
  have hk := (Nat.mul_le_mul_right K hn).trans (Nat.div_mul_le_self _ _)
  have hb := book_rate (s:=extent M (2*p+4+Nat.clog 2 d)) (b:=2*p+4)
    hm he (by unfold extent; omega)
  have hs := shelf_rate (s:=extent M (2*p+4+Nat.clog 2 d)) (b:=Nat.clog 2 d)
    hm he hk (by unfold extent; omega)
  unfold steps turnCount
  omega

end FourierSchur.RegisterLoading.Turn

end
end

-- Retained Registers One
section

/-! Action of one actual bit-controlled time cell. The central physical
circuit is common to both values of the selected qubit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open InteractionLayerGeneral (Pointwise TurnLayout CutLayout turn_phase cut_phase cut_rows
  turn_device cut_device changed_cancel)
open scoped Classical
variable {V B : Family} {δ : ℝ} {t : ℕ} {u : ℕ → ℝ}

theorem middle {X : Type} {m l z : ℕ}
    {u v i j : X → Space m} {a b : X → Space l}
    (h₁ : PortAction (itemPhase width true z).2 u i 0)
    (h₂ : PortAction (itemPhase width false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : Pointwise (itemPulse V (t+2) (retainAt width) z) a b δ) :
    Pointwise (Planes.middle V B t z) u v δ := by
  intro k
  let f := fun _ : Unit => k
  let F := frame B (itemPulse V (t+2) (retainAt width))
  let L := itemPhase width true z
  let R := itemPhase width false z
  have hm : PortAction (F z).2 (fun _ : Unit => i k) (fun _ => j k) δ :=
    frame_action (A:=B) (F:=itemPulse V (t+2) (retainAt width)) (z:=z)
      (ha.reindex f) (hb.reindex f) (hf k)
  have hc := chain_action (c:=chain L (F z)) (c':=R)
    (chain_action (c:=L) (c':=F z) (h₁.reindex f) hm) (h₂.reindex f)
  rw [zero_add,add_zero] at hc
  exact hc

variable [Timing]

theorem wrap {X : Type} {m n z l : ℕ} {β : Bool}
    {x y : X → Space n} {v v' : X → Space m}
    (h : PortAction (Address.physical t u (Nat.pair z l)).2 x (target β v) 0)
    (g : PortAction (Address.physical t u (Nat.pair z l)).2 y (target β v') 0)
    (hf : Pointwise (Planes.middle V B t z) v v' δ) :
    Pointwise (Planes.one V B u t (Nat.pair z l)) x y δ := by
  intro k
  let f := fun _ : Unit => k
  have he : PortAction (Planes.attach 1 0 1 (Planes.middle V B t (Nat.pair z l).unpair.1)).2
      (fun _ : Unit => target β v k) (fun _ => target β v' k) δ := by
    rw [Nat.unpair_pair]
    exact spectator (c:=Planes.middle V B t z) β (hf k)
  exact frame_action (A:=Address.physical t u)
    (F:=fun q => Planes.attach 1 0 1 (Planes.middle V B t q.unpair.1))
    (z:=Nat.pair z l) (h.reindex f) (g.reindex f) he

end FourierSchur.RetainedRegisters.Selection

end
end

-- Interaction Layer General Broadcast
section

/-! Execute a complete physical cell from the two exact loader actions.
Single-point propagation is sufficient because the points are arbitrary
coherent input amplitudes, including the vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing registerWidth active rowClock prec)
open InteractionLayerLedger (wave)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open scoped Classical

variable {N M d w D t G R K a b : ℕ} {V A B : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X}

theorem whole {P n m l z : ℕ} {W : ℕ → ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (itemPhase W true z).2 u i 0)
    (h₂ : PortAction (itemPhase W false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : Pointwise (largePulse V P (t+2) (retainAt W) z) a b δ) :
    Pointwise (assembly V A B P t W z) x y δ := by
  intro k
  let f := fun _ : Unit => k

  let F := frame B (largePulse V P (t+2) (retainAt W))
  let L := itemPhase W true z
  let R := itemPhase W false z
  have hm : PortAction (F z).2 (fun _ : Unit => i k) (fun _ => j k) δ :=
    frame_action (A:=B) (F:=largePulse V P (t+2) (retainAt W)) (z:=z)
      (ha.reindex f) (hb.reindex f) (hf k)
  have hc := chain_action (c:=chain L (F z)) (c':=R)
    (chain_action (c:=L) (c':=F z) (h₁.reindex f) hm) (h₂.reindex f)
  rw [zero_add,add_zero] at hc
  exact frame_action (A:=A) (F:=fun r => chain (chain (itemPhase W true r)
    (F r)) (itemPhase W false r)) (z:=z) (h.reindex f) (g.reindex f) hc

variable [Timing]
open RegisterBus.Schedule (lanes least Good)

def Signal (U : Family) (u : ℕ → ℝ) (N H M d w D a b : ℕ) (δ : ℝ) (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  ∀ i j, j < pLevel N → ∀ r < N^6, ∀ c < iterations N Timing.power, ∀ l : Fin (lanes M d),
    ∀ x y : FullFamily M d (UnitInput M d w), ∀ α : UnitInput M d w → ℂ,
      (∀ k, Fired D w (prec N) ((enumerate M d).symm l)
        (active N M d r c l.val k.val.val) (rowClock u q i j r c l.val) (x k) (y k)) →
      (∀ x₀, ‖wave hd α x x₀‖ ≤ 1) →
      ∀ x₀, step (U (itemKey q i j r c l.val)) (packed hd α x x₀) (packed hd α y x₀)
        (slotError H M d D δ)

def driver (V B : Family) (u : ℕ → ℝ) (t : ℕ) :=
  assembly V (Prepare.Wide.ready (multiplier Timing.power) u) B Timing.power t
    (registerWidth (multiplier Timing.power))

theorem current_action (hn : least ≤ N) (hi : Installed V lib (multiplier Timing.power*N) M D G R δ) (hg : G ≤ (multiplier Timing.power*N)^t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : TurnLayout B (multiplier Timing.power*N) N M d w D a b (by omega)) (hc : CutLayout B (multiplier Timing.power*N) N M d w D a b (by omega))
    (u : ℕ → ℝ) :
    Signal (driver V B u t) u N (multiplier Timing.power*N) M d w D a b δ (by omega) := by
  intro i j _ r _ c _ l x y α hf hx
  let q := request N M d w D a b
  have hd' : 1 ≤ d := by omega
  have hN := (QueryPulseThreshold.base hi.1).1
  have hm := (hi.2.2.1 d hd' hj).sites
  have hG := hg.trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ t+2))
  have hε : 0 ≤ slotError (multiplier Timing.power*N) M d D δ := by
    have hδ := (hi.2.2.1 d hd' hj).tolerance
    unfold slotError roundoff
    positivity
  have hnorm (e) : ‖packed hd' α x e‖ ≤ 1 := (packed_norm hd' α x e).trans_le (hx e)
  obtain ⟨l,rfl⟩ := (enumerate M d).surjective l
  rw [Equiv.symm_apply_apply] at hf
  rcases l with ⟨g,⟨side,e,l⟩|⟨l,p⟩⟩
  · let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    have h := whole (A:=Prepare.Wide.ready (multiplier Timing.power) u) (P:=Timing.power) (B:=B) (V:=V) (t:=t) (W:=registerWidth (multiplier Timing.power)) (z:=z)
      (prep_turn (multiplier Timing.power) u hn hm hd' w D a b i j r c g side e l α x)
      (prep_turn (multiplier Timing.power) u hn hm hd' w D a b i j r c g side e l α y)
      (turn_phase (multiplier Timing.power) hm hd' N w D a b i j r c g side e l true en τ α x)
      (turn_phase (multiplier Timing.power) hm hd' N w D a b i j r c g side e l false en τ α y)
      (ht i j r c g side e l τ α x) (ht i j r c g side e l τ α y)
      (turn_device hi hG hd' hj hw a b i j r c α (en:=en) hf)
    exact h.step hε hnorm
  · let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    obtain ⟨rs,ha,hb⟩ := cut_rows (en:=en) hf
    have hret := cut_phase (multiplier Timing.power) hm hd N w D a b i j r c g l p false en τ ha α (changed rs p true y)
    rw [changed_cancel] at hret
    have hpos : 0 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hd
    have hk := (Nat.mod_lt l.val hpos).le
    have h := whole (A:=Prepare.Wide.ready (multiplier Timing.power) u) (P:=Timing.power) (B:=B) (V:=V) (t:=t) (W:=registerWidth (multiplier Timing.power)) (z:=z)
      (prep_cut (multiplier Timing.power) u hn hm hd' w D a b i j r c g l p α x)
      (prep_cut (multiplier Timing.power) u hn hm hd' w D a b i j r c g l p α y)
      (cut_phase (multiplier Timing.power) hm hd N w D a b i j r c g l p true en τ ha α x) hret
      (hc i j r c g l p τ α (changed rs p true x) rs ha hk)
      (hc i j r c g l p τ α (changed rs p true y) rs ha hk)
      (cut_device hi hG hd' hj hw a b i j r c α g l p hk ha hb)
    exact h.step hε hnorm

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Register Loading Cut Scale
section

/-! One generated cut bucket. After the site preprocessing, only marks,
notice words, shifted letters and two clocks are read. All slot bits
are then computed by sorted joins and a local clock/letter multiplexer. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open BitCircuit (code)
open InteractionLayerRoute (Keys Cell times notices shifts readRows search)
open InteractionLayerNext.Slot (payload)
open InteractionLayerEvolve (fiber lane signAt cutBits)
open QueryScan (marks len)
open QueryKey (Layer Static bits)
open QueryCapacity (buckets)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
variable {S : Type} [Fintype S] [DecidableEq S] {n u M N K j d m p : ℕ}
  {A H D : DataBank} {X Y : ℕ → ℕ} {v : ℕ → Bool}
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
  {z : Keys (2*M) d}

def cutCost (M N K p d j : ℕ) :=
  bookCount M N 2 + (shelfCount M N K (bits d) + patchCost p K j*N)
def cutBase (n M N K d : ℕ) := n+bookCount M N 2 + shelfCount M N K (bits d)
def cutRows (n u M N K p d j : ℕ) (A H D : DataBank) (X Y : ℕ → ℕ) :=
  let r := n+bookCount M N 2
  concatAt (bookCount M N 2) (bookRows n u M N K 2 A H)
    (concatAt (shelfCount M N K (bits d)) (shelfRows r u M N K (bits d) A D)
      (patchRows (cutBase n M N K d) p K j (bookCell n M N 2) X Y
        (shelfFlag r M N K (bits d)) (shelfWord r M N K (bits d))))
def cutBank (n M N K p d j : ℕ) := patchBank (cutBase n M N K d) p K j

theorem cut_safe (hu : u+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hh : Available n (2*M) 2 H) (hd : Available n (2*M) (bits d) D)
    (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y)
    (hj : j ≤ d) (N K : ℕ) : Live n (cutCost M N K p d j) (cutRows n u M N K p d j A H D X Y) := by
  have hb := Nat.le_add_right n (bookCount M N 2)
  have hs := Nat.le_add_right (n+bookCount M N 2) (shelfCount M N K (bits d))
  have hr := hb.trans hs
  have hl := shelf_before (hu.trans hb) (raiseBank ha hb) (raiseBank hd hb) N K
  exact concat_safe (book_safe hu ha hh N K) (concat_safe
    (shelf_safe (hu.trans hb) (raiseBank ha hb) (raiseBank hd hb) N K)
    (patch_safe (raiseBank (book_before hu hh N) hs) (hx.weaken hr) (hy.weaken hr)
      (fun c => (hl c).1) (fun c => (hl c).2) ((Nat.clog_mono_right 2 hj).trans (Nat.le_add_right _ 2))))

theorem cut_before (n M N K p d j : ℕ) : Available (n+cutCost M N K p d j) N
    (InteractionLayerNext.Slot.width p K j) (cutBank n M N K p d j) := by
  rw [cutCost,← Nat.add_assoc,← Nat.add_assoc]
  exact patch_before _ _ _ _ _

theorem cut_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hk : K ∈ buckets M)
    (hn : N ≤ 4*M/K) (hj : 0 < j) (hd : j ≤ d) (s : Bool → ℝ)
    (hu : FixedPair v u) (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hh : Carries v H (notices d j (signAt o rs ∘ e) z)) (hw : Carries v D (shifts z (x ∘ e)))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    (h : Runs n (cutCost M N K p d j) (cutRows n u M N K p d j A H D X Y) v) (a : Fin N) :
    Reads v (cutBank n M N K p d j a.val) (payload (cutBits p s e o rs m z x) ⟨K,j,a.val⟩) := by
  obtain ⟨hb,ht₀⟩ := concat_run h
  obtain ⟨hf,hg⟩ := concat_run ht₀
  have he := hn.trans (Nat.div_le_self _ _)
  have hb' := book_run z hk he (notices d j (signAt o rs ∘ e) z) hu ha hh hb
  have hf' := shelf_run z hk he (shifts z (x ∘ e)) hu ha hw hf
  let f := fun c => readRows z K N c (shifts z (x ∘ e))
  have hw' : Nat.clog 2 j ≤ bits d := (Nat.clog_mono_right 2 hd).trans (Nat.le_add_right _ 2)
  have hp := patch_run (f:=f) (times p s) hb' ht ht' (fun c i => (hf' c i).1)
    (fun c i => (hf' c i).2) hw' hg a
  have hl' := cut_low (p:=p) hl hs hx hz hr hk a (a.isLt.trans_le hn) hj hd s
  dsimp only at hl'
  rw [← hl']
  exact hp

end FourierSchur.RegisterLoading

end
end

-- Register Loading Bus
section

/-! All reads are from the retained header or the incoming word. In the
inverse direction the same header lies after the compact payload. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.RegisterLoading.Bus
open SmallUniform Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open RegisterBus.Clock (header pair)
open InteractionLayerRoute (times)
open InteractionLayerEvolve (clocks)
open ElementaryFixed (quant)
variable {n p M d a : ℕ} {v : ℕ → Bool}

def keep (p M : ℕ) := header p M + 2*M
def size (p M d : ℕ) := RegisterBus.input (header p M) (2*M) d
def clock (p M : ℕ) (k : Fin (M+1)) (b : Bool) (τ : ℝ) :=
  join (code k) (pair p b τ)
def prefixBits (p M : ℕ) (k : Fin (M+1)) (b : Bool) (τ : ℝ) (arm : Bits (2*M)) :
    Bits (keep p M) := join (clock p M k b τ) arm

def seqAt (a j : ℕ) := a+j
def enable (a M : ℕ) := a+Nat.clog 2 (M+1)
def plus (a M : ℕ) := seqAt (enable a M+1)
def minus (a p M : ℕ) := seqAt (enable a M+1+(2*p+4))
def letters (p M d : ℕ) := wordAt (keep p M) (Nat.clog 2 d)

theorem seqAt_safe (h : a+n ≤ p) : Accepts p n (seqAt a) := by
  intro j hj
  unfold seqAt
  omega

theorem front_safe (p M d : ℕ) : keep p M ≤ size p M d := Nat.le_add_right _ _
theorem letters_safe (p M d : ℕ) :
    Available (size p M d) (2*M) (Nat.clog 2 d) (letters p M d) := wordAt_before _ _ _

theorem prefix_safe (h : a+keep p M ≤ n) :
    Accepts n (Nat.clog 2 (M+1)) (seqAt a) ∧ enable a M < n ∧
    Accepts n (2*p+4) (plus a M) ∧ Accepts n (2*p+4) (minus a p M) := by
  unfold keep header RegisterBus.Clock.span at h
  unfold plus minus enable
  exact ⟨seqAt_safe (by omega),by omega,seqAt_safe (by omega),seqAt_safe (by omega)⟩

theorem prefix_read {k : Fin (M+1)} {b : Bool} {τ : ℝ} {arm : Bits (2*M)}
    (h : AtBits v a (prefixBits p M k b τ arm)) :
    Reads v (seqAt a) (code k) ∧ v (enable a M) = b ∧
    Reads v (minus a p M) (code (times p (clocks (-τ))).1) ∧
    Reads v (plus a M) (code (times p (clocks (-τ))).2) := by
  obtain ⟨hc,_⟩ := at_join.mp h
  obtain ⟨hk,hp⟩ := at_join.mp hc
  obtain ⟨hb,ht⟩ := at_join.mp hp
  obtain ⟨ht₁,ht₂⟩ := at_join.mp ht
  have he : (times p (clocks (-τ))).2 = quant p τ := by simp [times,clocks]
  rw [he]
  exact ⟨hk,hb 0,ht₂,ht₁⟩

theorem read_input {k : Fin (M+1)} {b : Bool} {τ : ℝ} {arm : Bits (2*M)}
    {x : Fin (2*M) → Fin d} (h : AtBits v 0 (RegisterBus.bits (clock p M k b τ) arm x)) :
    Reads v id (prefixBits p M k b τ arm) ∧
    ∀ i : Fin (2*M), Reads v (letters p M d i.val) (code (x i)) := by
  obtain ⟨hs,hy⟩ := at_join.mp h
  rw [Nat.zero_add] at hy
  exact ⟨reads_seq hs,Turn.hot_at hy⟩

section
open A2TM EffectiveLibraryBits InteractionLayerWindow
variable {p M d a : ℕ → ℕ}

theorem keep_fast (hp : Fast p) (hm : Fast M) : Fast (fun q => keep (p q) (M q)) :=
  nplus (RegisterBus.Clock.header_fast hp hm) (nprod (fast_const 2) hm)

theorem size_fast (hp : Fast p) (hm : Fast M) (hd : Fast d) :
    Fast (fun q => size (p q) (M q) (d q)) :=
  nplus (keep_fast hp hm) (nprod (nprod (fast_const 2) hm) (clog_fast.comp hd))

theorem seqAt_fast (ha : Fast a) : TableBits (fun q => seqAt (a q)) :=
  fun {_} hi => nplus ha hi

theorem enable_fast (ha : Fast a) (hm : Fast M) :
    Fast (fun q => enable (a q) (M q)) :=
  nplus ha (clog_fast.comp (nplus hm (fast_const 1)))

theorem plus_fast (ha : Fast a) (hm : Fast M) :
    TableBits (fun q => plus (a q) (M q)) :=
  fun {_} hi => seqAt_fast (nplus (enable_fast ha hm) (fast_const 1)) hi

theorem minus_fast (ha : Fast a) (hp : Fast p) (hm : Fast M) :
    TableBits (fun q => minus (a q) (p q) (M q)) :=
  fun {_} hi => seqAt_fast (nplus (nplus (enable_fast ha hm) (fast_const 1)) (precision_fast hp)) hi

theorem letters_fast (hp : Fast p) (hm : Fast M) (hd : Fast d) :
    BinaryBank (fun q => letters (p q) (M q) (d q)) :=
  fun {_} hi {_} hj => wordAt_fast (keep_fast hp hm) (clog_fast.comp hd) hi hj

end
end FourierSchur.RegisterLoading.Bus

end
end

-- Ordering Inverse Layout
section

/-! Exact positions of the two banks, the untouched prefix, the retained
keys and the idle symbols. The suffix starts after the distinct banks. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.OrderingInverse.Back
open Model OriginalAlphabet SmallUniform RegisterLoading
open InteractionLayerNext InteractionLayerNext.Slot
open InteractionLayerRoute (Keys)
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
open QueryKey (keyBits)
open BitCircuit (code)
open Rack (Seen open_links secondAt)
variable {S : Type} {M p d m t : ℕ} {v : ℕ → Bool}

def table (M d m : ℕ) := orderedTable M (two (lowerSize d m) (upperSize d m))
def start (M p d m t : ℕ) := Slot.span p (cutWidth t M d) (table M d m)
def finish (M d t : ℕ) := t + 2*M*Nat.clog 2 d
def offset (M p d m : ℕ) := footprint p (table M d m)
def prefixAt (M p d m i : ℕ) := offset M p d m + i
def keysAt (M p d m t : ℕ) := wordAt (offset M p d m+t) (keyBits (2*M) d+1)
def idleAt (M p d m t : ℕ) :=
  wordAt (offset M p d m+t+2*M*(keyBits (2*M) d+1)) (Nat.clog 2 (d+1))

theorem start_eq (M p d m t : ℕ) :
    start M p d m t = offset M p d m + (t +
      (2*M*(keyBits (2*M) d+1) + 2*M*Nat.clog 2 (d+1))) := by
  rw [start,span_sum,tag_width]
  rfl

theorem ports (M p d m t : ℕ) :
    let a := start M p d m t
    Accepts a (offset M p d m) id ∧ Accepts a t (prefixAt M p d m) ∧
    Available a (2*M) (keyBits (2*M) d+1) (keysAt M p d m t) ∧
    Available a (2*M) (Nat.clog 2 (d+1)) (idleAt M p d m t) := by
  rw [start_eq]
  exact ⟨(seq_safe _).weaken (Nat.le_add_right _ _),
    (seq_at _ _).weaken (by omega),raiseBank (wordAt_before _ _ _) (by omega),
    raiseBank (wordAt_before _ _ _) (by omega)⟩

theorem ports_read {e : Fin (2*M) ≃ S} {q : Keys (2*M) d} {x : S → Fin d}
    {tag : Bits t} {u : Payload p}
    (h : AtBits v 0 (rows₀ p u (retag t M d (cutTag e q x tag)) (table M d m))) :
    Seen v id u 0 (perAlphabet M (lowerSize d m)) ∧
    Seen v id u (secondAt p M (lowerSize d m) (upperSize d m)) (perAlphabet M (upperSize d m)) ∧
    Reads v (prefixAt M p d m) tag ∧
    (∀ i : Fin (2*M), Reads v (keysAt M p d m t i.val) (code (q i))) ∧
    (∀ i : Fin (2*M), Reads v (idleAt M p d m t i.val) (code (idleLetter e q x i))) := by
  obtain ⟨hf,hg,hr⟩ := open_links (A:=id) (v:=v) (f:=lowerSize d m) (g:=upperSize d m) h
  have ht : AtBits v (offset M p d m) (retag t M d (cutTag e q x tag)) := hr
  have hu := unpack_echo ht
  obtain ⟨ht',hs⟩ := at_join.mp hu
  obtain ⟨hq,hi⟩ := at_join.mp hs
  refine ⟨hf,hg,reads_at ht',?_,?_⟩
  · intro i
    unfold keysAt
    rw [← site_width]
    exact Turn.hot_at hq i
  · intro i
    unfold idleAt
    rw [← site_width]
    exact Turn.hot_at hi i

section
open A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast keyBits_fast)
variable {M p d m t : ℕ → ℕ}

theorem start_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t) :
    Fast (fun q => start (M q) (p q) (d q) (m q) (t q)) :=
  two_span_fast hp (tag_width_fast ht hm hd) hm (lowerSize_fast hd he) (upperSize_fast hd he)
theorem finish_fast (hm : Fast M) (hd : Fast d) (ht : Fast t) :
    Fast (fun q => finish (M q) (d q) (t q)) :=
  nplus ht (nprod (nprod (fast_const 2) hm) (clog_fast.comp hd))
theorem offset_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    Fast (fun q => offset (M q) (p q) (d q) (m q)) :=
  Rack.pair_fast hp hm (lowerSize_fast hd he) (upperSize_fast hd he)
theorem prefixAt_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    TableBits (fun q => prefixAt (M q) (p q) (d q) (m q)) :=
  fun {_} hi => nplus (offset_fast hm hp hd he) hi
theorem keysAt_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t) :
    BinaryBank (fun q => keysAt (M q) (p q) (d q) (m q) (t q)) :=
  wordAt_fast (nplus (offset_fast hm hp hd he) ht)
    (nplus (keyBits_fast (nprod (fast_const 2) hm) hd) (fast_const 1))
theorem idleAt_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t) :
    BinaryBank (fun q => idleAt (M q) (p q) (d q) (m q) (t q)) := by
  have hh := nprod (fast_const 2) hm
  intro i hi
  exact wordAt_fast (nplus (nplus (offset_fast hm hp hd he) ht)
    (nprod hh (nplus (keyBits_fast hh hd) (fast_const 1)))) (clog_fast.comp (nplus hd (fast_const 1))) hi
end

end FourierSchur.OrderingInverse.Back

end
end

-- Retained Registers Point
section

/-! The complete bit-controlled pulse at a physical address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open InteractionLayerGeneral (Pointwise TurnLayout CutLayout turn_phase cut_phase cut_rows
  turn_device cut_device changed_cancel)
open scoped Classical
variable {V B : Family} {δ : ℝ} {t : ℕ} {u : ℕ → ℝ}

variable [Timing] {N M d D w G R a b m : ℕ} {lib : Library}

theorem plane_action (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hN : least ≤ N) (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : TurnLayout B N N M d w D a b (by omega))
    (hc : CutLayout B N N M d w D a b (by omega))
    (u : ℕ → ℝ) (i j r c : ℕ) (l : Fin (Fintype.card (Band M d)))
    {o : ℕ} (β : Bool) (ho : o ≤ N^t)
    (x y : FullFamily M d (UnitInput M d w)) (α : UnitInput M d w → ℂ)
    (hf : ∀ k : Positive M, Fired D w m ((enumerate M d).symm l)
      (active N M d r c l.val k.val.val)
      (delay β o (rowClock u (request N M d w D a b) i j r c l.val)) (x k) (y k)) :
    Pointwise (Planes.one V B u t (Nat.pair (itemKey (request N M d w D a b) i j r c l.val) o))
      (source β (by omega) α x) (source β (by omega) α y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  let q := request N M d w D a b
  have hd' : 1 ≤ d := by omega
  have hN' := (QueryPulseThreshold.base hi.1).1
  have hm := (hi.2.2.1 d hd' hj).sites
  have hG := hg.trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ t+2))
  obtain ⟨l,rfl⟩ := (enumerate M d).surjective l
  rw [Equiv.symm_apply_apply] at hf
  rcases l with ⟨g,⟨side,e,l⟩|⟨l,p⟩⟩
  · let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := delay β o (rowClock u q i j r c s)
    have core := middle (B:=B) (V:=V) (t:=t) (z:=z)
      (turn_phase hm hd' N w D a b i j r c g side e l true en τ α x)
      (turn_phase hm hd' N w D a b i j r c g side e l false en τ α y)
      (ht i j r c g side e l τ α x) (ht i j r c g side e l τ α y)
      (turn_device hi hG hd' hj hw a b i j r c α (en:=en) hf)
    exact wrap (β:=β) (z:=z) (u:=u) (l:=o)
      (prep_turn_bit u hN hm hd' w D a b i j r c g side e l β ho α x)
      (prep_turn_bit u hN hm hd' w D a b i j r c g side e l β ho α y) core
  · let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := delay β o (rowClock u q i j r c s)
    obtain ⟨rs,ha,hb⟩ := cut_rows (en:=en) hf
    have hret := cut_phase hm hd N w D a b i j r c g l p false en τ ha α (changed rs p true y)
    rw [changed_cancel] at hret
    have hpos : 0 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hd
    have hk := (Nat.mod_lt l.val hpos).le
    have core := middle (B:=B) (V:=V) (t:=t) (z:=z)
      (cut_phase hm hd N w D a b i j r c g l p true en τ ha α x) hret
      (hc i j r c g l p τ α (changed rs p true x) rs ha hk)
      (hc i j r c g l p τ α (changed rs p true y) rs ha hk)
      (cut_device hi hG hd' hj hw a b i j r c α g l p hk ha hb)
    exact wrap (β:=β) (z:=z) (u:=u) (l:=o)
      (prep_cut_bit u hN hm hd' w D a b i j r c g l p β ho α x)
      (prep_cut_bit u hN hm hd' w D a b i j r c g l p β ho α y) core

end FourierSchur.RetainedRegisters.Selection

end
end

-- Register Loading Cut TM
section

/-! Binary access to the exact cut bucket circuit and its total price.
The price includes both sorted arm reads and all empty positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryKey (bits)

theorem cut_rate {M N K : ℕ} (hm : 0 < M) (hn : N ≤ 4*M/K) (p d j : ℕ) :
    cutCost M N K p d j ≤
      26*price M (extent M (bits d)) + M*(4*(17+6*p)+16*(1+Nat.clog 2 j)) := by
  have hu := hn.trans (Nat.div_le_self _ _)
  have hk := (Nat.mul_le_mul_right K hn).trans (Nat.div_mul_le_self _ _)
  have h₁ := book_rate (b:=2) (s:=extent M (bits d)) hm hu (by unfold extent bits; omega)
  have h₂ := shelf_rate (s:=extent M (bits d)) (b:=bits d) hm hu hk le_rfl
  have h₃ := patch_rate hn p j
  unfold cutCost
  omega

variable {n z M N K p d j : ℕ → ℕ} {A H D : ℕ → DataBank} {X Y : ℕ → ℕ → ℕ}

theorem cutCost_fast (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    Fast (fun i => cutCost (M i) (N i) (K i) (p i) (d i) (j i)) :=
  nplus (bookCount_fast hm hn (fast_const 2))
    (nplus (shelfCount_fast hm hn hk (InteractionLayerWindow.bits_fast hd))
      (nprod (patchCost_fast hp hk hj) hn))

theorem cutBase_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hd : Fast d) : Fast (fun i => cutBase (n i) (M i) (N i) (K i) (d i)) :=
  nplus (nplus hu (bookCount_fast hm hn (fast_const 2)))
    (shelfCount_fast hm hn hk (InteractionLayerWindow.bits_fast hd))

theorem cutBank_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    BinaryBank (fun i => cutBank (n i) (M i) (N i) (K i) (p i) (d i) (j i)) :=
  fun {_} hi {_} hl => patchBank_fast (cutBase_fast hu hm hn hk hd) hp hk hj hi hl

theorem cutRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hp : Fast p) (hd : Fast d) (hj : Fast j) (ha : BinaryBank A) (hh : BinaryBank H)
    (hw : BinaryBank D) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun i => cutRows (n i) (z i) (M i) (N i) (K i) (p i) (d i) (j i)
      (A i) (H i) (D i) (X i) (Y i)) := by
  have h₁ := bookCount_fast hm hn (fast_const 2)
  have h₂ := nplus hu h₁
  have hb := InteractionLayerWindow.bits_fast hd
  let r := fun i => n i + bookCount (M i) (N i) 2
  let F := fun i => shelfFlag (r i) (M i) (N i) (K i) (bits (d i))
  let W := fun i => shelfWord (r i) (M i) (N i) (K i) (bits (d i))
  have hf (c : Bool) : TableBits (fun i => F i c) := shelfFlag_fast h₂ hm hn hk hb (fast_const c)
  have hd' (c : Bool) : BinaryBank (fun i => W i c) :=
    shelfWord_fast h₂ hm hn hk hb (fast_const c)
  intro i hi
  refine concat_fast h₁ (bookRows_fast hu hz hm hn hk (fast_const 2) ha hh) ?_ hi
  intro l hl
  exact concat_fast (shelfCount_fast hm hn hk hb) (shelfRows_fast h₂ hz hm hn hk hb ha hw)
    (patchRows_fast (F:=F) (D:=W) (cutBase_fast hu hm hn hk hd)
      hp hk hj (bookCell_fast hu hm hn (fast_const 2)) hx hy hf hd') hl

end FourierSchur.RegisterLoading

end
end

-- Main Swap Turn Keys
section

/-! Both transfer directions recover the marks from one retained
length tag. No semantic use of the turn controls is required for the
bound on bucket length. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPort
open Model SmallUniform
open InteractionLayerAddress (readKeys staticMask cutoff chooseKeys blankArm keys_agree)
open InteractionLayerShare (Positive ordering)
open InteractionLayerWindow (markWidth)
open InteractionLayerNext.Slot (two span orderedTable rows₀ payload perAlphabet used)
open PrefixCoordinates (Sites)
open BitCircuit (code)
open InteractionLayerRoute (fullBits)
open RegisterLoading.Rack (Seen Peek links links_read open_links)
open RegisterLoading.Bus (keep clock prefixBits seqAt enable minus)
open scoped Classical
variable {M g e j p n a d : ℕ} {c b : Bool} {v : ℕ → Bool}
  {k : Fin (M+1)} {τ : ℝ} {arm : Bits (2*M)}

abbrev keys (M g e j : ℕ) (side b : Bool) (k : Fin (M+1)) :=
  readKeys (ordering M) e side (InteractionLayerCommon.index g j) b k

theorem lengths (M g e j : ℕ) (side b : Bool) (k : Fin (M+1)) :
    ∀ i, QueryScan.len (keys M g e j side b k) i ≤ M := by
  let l := InteractionLayerCommon.index g j
  let U (c : Bool) (s : Fin (2^g)) :=
    (staticMask M e side l c s).filter (fun a => b = true ∧ cutoff e a < k.val)
  have hz (c : Bool) (s : Fin (2^g)) : U c s ⊆ QueryCapacity.zone M side := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp
      (Finset.mem_filter.mp hx).1).2.1⟩
  have he : keys M g e j side b k =
      InteractionLayerEvolve.rotationKey (ordering M) (U false) (U true) := by
    funext i
    unfold keys readKeys chooseKeys
    by_cases hc : cutoff e (ordering M i) < k.val
    · rw [if_pos hc]
      by_cases hb : b = true
      · rw [if_pos hb]
        apply keys_agree
        intro a
        simp [U,hc,hb,l]
      · rw [if_neg hb]
        apply keys_agree
        intro a
        simp [U,blankArm,hb]
    · rw [if_neg hc]
      apply keys_agree
      intro a
      simp [U,blankArm,hc]
  rw [he]
  exact InteractionLayerEvolve.rotation_bound (ordering M) (b:=side)
    (fun s => Finset.union_subset (hz false s) (hz true s))

def cost (M g : ℕ) := 2+turnCost M g+markCount (2*M) (TurnPair.width M g)
def base (n M g : ℕ) := n+2+turnCost M g

def rows (n a M g e j : ℕ) (side : Bool) :=
  concatAt (2+turnCost M g)
    (concatAt 2 firstPair (turnKeys (n+2) M g e j side (seqAt a) (enable a M)))
    (markRows (base n M g) n (2*M) (TurnPair.width M g) (turnBank (n+2) M g))

def bank (n M g : ℕ) :=
  markBank (base n M g) n (2*M) (TurnPair.width M g) (turnBank (n+2) M g)

theorem prepare (ha : a+keep p M ≤ n) (g e j : ℕ) (side : Bool) :
    Live n (cost M g) (rows n a M g e j side) ∧
    Available (n+cost M g) (2*M) (markWidth (2*M)) (bank n M g) := by
  obtain ⟨hp,he,_⟩ := Bus.prefix_safe (ha.trans (Nat.le_add_right n 2))
  have h := mark_safe (z:=n) (Nat.le_add_right _ _) (turnBank_before (n+2) M g)
  unfold rows cost bank base
  rw [← Nat.add_assoc,← Nat.add_assoc n]
  refine ⟨concat_safe (concat_safe (firstPair_safe _) (turnKeys_safe hp he g e j side)) ?_,h.2⟩
  rw [← Nat.add_assoc]
  exact h.1

theorem decode (hp : AtBits v a (prefixBits p M k b τ arm))
    (hr : Runs n (cost M g) (rows n a M g e j c) v) :
    FixedPair v n ∧ ∀ i, Reads v (bank n M g i.val)
      (code (QueryScan.marks (keys M g e j c b k) i)) := by
  obtain ⟨hs,ht⟩ := concat_run hr
  obtain ⟨hz,hu⟩ := concat_run hs
  have hf := firstPair_run hz
  obtain ⟨hk,hb,_⟩ := Bus.prefix_read hp
  have h := turnKeys_run hk hu
  rw [hb] at h
  rw [← Nat.add_assoc] at ht
  exact ⟨hf,mark_run (keys M g e j c b k) hf h ht⟩

end FourierSchur.RegisterLoading.TurnPort

end
end

-- Circuit Printer Planes Cell
section

/-! Every logical vector at each retained value uses the same physical
program. Only the chosen wire differs from one visit to the next. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open QueryPhysical (Library accuracy)
open RetainedRegisters (clock)
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least Accurate lanes prec)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerGeneral (packed TurnLayout CutLayout)
open SchurControl (store)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z s : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a}

open RetainedRegisters.Selection (split_fired plane_action)
open RegisterBus (Fired)

theorem scaled_cell (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hN : least ≤ N) (hp : Slot.bits 1 ≤ N) (ht : 11 ≤ t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (ha : a ≤ N^t) (hτ : Function.Injective τ)
    (hturn : TurnLayout B N N M d w D α β (by omega))
    (hcut : CutLayout B N N M d w D α β (by omega))
    (u : ℕ → ℝ) (i j r c : ℕ) (l : Fin (lanes M d))
    (hb : boundedAt B (itemKey (request N M d w D α β) i j r c l.val) (M*N^t))
    {ξ : ℝ} (hu : Accurate N M d ξ (rowClock u (request N M d w D α β) i j))
    (x y : J → FullFamily M d (UnitInput M d w)) (f : J → UnitInput M d w → ℂ)
    (v : J → UnitInput M d w)
    (hf : ∀ e, ∀ k : Positive M, Fired D w (prec N+a) ((enumerate M d).symm l)
      (active N M d r c l.val k.val.val)
      (clock τ e * rowClock u (request N M d w D α β) i j r c l.val)
      (x e k) (y e k))
    (hx : ‖store τ (fun e => packed (by omega : 1 ≤ d) (f e) (x e) (v e))‖ ≤ 1) :
    let z := itemKey (request N M d w D α β) i j r c l.val
    step (item V B u t a z)
      (store τ (fun e => packed (by omega : 1 ≤ d) (f e) (x e) (v e)))
      (store τ (fun e => packed (by omega : 1 ≤ d) (f e) (y e) (v e)))
      (a * (2 * accuracy (Slot.bits N) M d D δ)) := by
  intro z₀
  have hz := hu r c l.val
  obtain ⟨⟨W,hW⟩,hR,_⟩ := hz
  choose g hg₀ hga hstep using fun e k =>
    split_fired (m:=prec N) e (hf e k) (fun _ => ⟨W,hW,hR⟩)
  let F : ℕ → J → FullFamily M d (UnitInput M d w) :=
    fun r e k => g e k r
  have h₀ : F 0 = x := funext fun e => funext fun k => hg₀ e k
  have h₁ : F a = y := funext fun e => funext fun k => hga e k
  have hM := (hi.2.2.1 d (by omega) hj).sites
  have hε : 0 ≤ accuracy (Slot.bits N) M d D δ := by
    have hδ := (hi.2.2.1 d (by omega) hj).tolerance
    unfold QueryPhysical.accuracy QueryPhysical.roundoff
    positivity
  have hB : Prepare.payload z₀ = 2*M*Nat.clog 2 d := by simp [Prepare.payload,z₀]
  have hh : Prepare.headSize z₀ = Nat.clog 2 (M+1) := by
    have hh : 0 < Nat.clog 2 (M+1) := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (by simp; omega)
    simp [Prepare.headSize,z₀,max_eq_right (show 1 ≤ Nat.clog 2 (M+1) from hh)]
  have hF (o : ℕ) : (one V B u t (Nat.pair z₀ o)).1 ≤
      RegisterBus.Schedule.limit z₀ * work z₀ ^ (t+20) := by
    have hq := one_trace (u:=u) hi ht hp hM hm (by omega) hj hd' hg hb o
    have hr : work z₀ = N := by simp [work,z₀]
    have ha : RegisterBus.Schedule.limit z₀ = M := by simp [z₀]
    rw [ha,hr]
    exact hq.choose_spec.1
  let T := fun o e => packed (by omega : 1 ≤ d) (f e) (F o e) (v e)
  have ht₀ : ‖store τ (T 0)‖ ≤ 1 := by unfold T; rw [h₀]; exact hx
  have h := full_point hτ hB hh hF T ht₀ hε (fun o e =>
    plane_action hi hg hN hd hj hw hturn hcut u i j r c l (τ e o)
      (o.isLt.le.trans ha) (F o.val e) (F (o.val+1) e) (f e) (fun k => hstep e k o) (v e))
  unfold T at h
  rw [h₀,h₁] at h
  exact h

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Reserve
section

/-! The same number of rows fits every turn or cut at a given precision,
including a non-dyadic final size. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerNext A2TM EffectiveLibraryBits
variable {M N K j d : ℕ}

def reserve (M p d : ℕ) :=
  26*price M (extent M (2*p+4+QueryKey.bits d)) + M*(4*(17+6*p)+16*(1+Nat.clog 2 d))
def timeline (M p d : ℕ) := reserve M p d*bandCount M

theorem turn_rate (hm : 0 < M) (hn : N ≤ 4*M/K) (p d : ℕ) :
    turnCount M N K p d ≤ reserve M p d := by
  let s := extent M (2*p+4+QueryKey.bits d)
  have hu := hn.trans (Nat.div_le_self _ _)
  have hk := (Nat.mul_le_mul_right K hn).trans (Nat.div_mul_le_self _ _)
  have ha := book_rate (s:=s) (b:=2*p+4) hm hu (by unfold s extent; omega)
  have hb := shelf_rate (s:=s) (b:=Nat.clog 2 d) hm hu hk (by unfold s extent QueryKey.bits; omega)
  change _ ≤ 26*price M s + _
  unfold turnCount
  omega

theorem cut_rate (hm : 0 < M) (hn : N ≤ 4*M/K) (hj : j ≤ d) (p : ℕ) :
    cutCost M N K p d j ≤ reserve M p d := by
  let s := extent M (2*p+4+QueryKey.bits d)
  have hu := hn.trans (Nat.div_le_self _ _)
  have hk := (Nat.mul_le_mul_right K hn).trans (Nat.div_mul_le_self _ _)
  have ha := book_rate (s:=s) (b:=2) hm hu (by unfold s extent; omega)
  have hb := shelf_rate (s:=s) (b:=QueryKey.bits d) hm hu hk (by unfold s extent; omega)
  have hc : patchCost p K j*N ≤ M*(4*(17+6*p)+16*(1+Nat.clog 2 d)) :=
    (patch_rate hn p j).trans (Nat.mul_le_mul_left M (by have := Nat.clog_mono_right 2 hj; omega))
  change _ ≤ 26*price M s + _
  unfold cutCost
  omega

section
variable {M p d : ℕ → ℕ}

theorem reserve_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => reserve (M q) (p q) (d q)) := by
  have hw := extent_fast hm (nplus (precision_fast hp) (InteractionLayerWindow.bits_fast hd))
  have hu := nprod (fast_const 4) (nplus (fast_const 17) (nprod (fast_const 6) hp))
  have hv := nprod (fast_const 16) (nplus (fast_const 1) (InteractionLayerWindow.clog_fast.comp hd))
  exact nplus (nprod (fast_const 26) (price_fast hm hw)) (nprod hm (nplus hu hv))

theorem timeline_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => timeline (M q) (p q) (d q)) :=
  nprod (reserve_fast hm hp hd) (bandCount_fast hm)

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Circuit Printer Planes Execute
section

/-! A single complete scaled transport factor of the chronological tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open QueryPhysical (Library accuracy)
open RetainedRegisters (clock)
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least Accurate lanes prec)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerGeneral (packed TurnLayout CutLayout)
open SchurControl (store)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z s : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a}

open InteractionLayerGeneral (ScaledUnitStep plane advance sweep)
open RegisterBus.Schedule (node Good accurate)

namespace Config
variable [Nonempty (Fin d)] {u : ℕ → ℝ}
    (h : Config V B lib N M d w D α β G R t a δ)
include h

omit [Nonempty (Fin d)] in
theorem cells (hτ : Function.Injective τ) (i j : ℕ)
    {ξ : ℝ} (hu : Accurate N M d ξ (rowClock u (request N M d w D α β) i j)) :
    let q := request N M d w D α β
    ScaledUnitStep τ (item V B u t a) q i j N M w D (Planes.exponent t) h.hd
      (perPlane N M d D a δ) (rowClock u q i j) (UnitInput M d w) := by
  intro q r _ c _ l x y f v hf hx
  refine ⟨(h.width_in i j r c l.val u).1,?_⟩
  exact scaled_cell h.installed h.size h.clock h.bits h.exponent h.labels h.letters h.width
    h.sites_bound h.bound h.length hτ h.turns h.cuts u i j r c l (h.tables i j r c l.val)
    hu x y f v hf hx

theorem execute (hτ : Function.Injective τ) (hb : ∀ j, |RetainedRegisters.clock τ j| ≤ 1)
    (hu : Good funded u) (hab : α ≤ β) (i j : ℕ) (hj : j < pLevel N)
    (hh : let z := node N α β i j; -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power)
    (x : J → FullFamily M d (UnitInput M d w)) (f : J → UnitInput M d w → ℂ)
    (v : J → UnitInput M d w) (hs : ∀ j k l, QueryNarrow.Supported w (x j k l))
    (hx : ‖plane τ h.hd f x v‖ ≤ 1) :
    let q := request N M d w D α β
    step (sweep (item V B u t a) Timing.power (Planes.exponent t) (placeKey q i j))
      (plane τ h.hd f x v) (plane τ h.hd f (fun l => advance (node N α β i j * RetainedRegisters.clock τ l) (x l)) v)
      (defect N M d D a Timing.power δ) := by
  intro q
  have ht : Accurate N M d (-(D:ℝ) * node N α β i j) (rowClock u q i j) :=
    accurate hu h.clock hab hj
  have hc := RetainedRegisters.Distribution.track h.clock h.hd h.letters h.sites h.width
    h.sites_bound h.cap_bound hh ht hb x hs
  exact InteractionLayerGeneral.scaled_sweep hτ h.labels f v h.room hx hc (h.cells hτ i j ht)

end Config
end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Split
section

/-! The complete cut alphabet with the same compact layout as the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks len)
open InteractionLayerRoute (Keys notices shifts times)
open InteractionLayerEvolve (fiber signAt cutBits)
open QueryKey (Layer Static bits)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
variable {S : Type} [Fintype S] [DecidableEq S] {n u M j d m p : ℕ}
    {A H D : DataBank} {X Y : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def splitRows (n u M p d j : ℕ) (A H D : DataBank) (X Y : ℕ → ℕ) :=
  rows n (reserve M p d)
    (fun i => cutCost M (gridCopies M i) (bandK M i) p d j)
    (fun i k => cutRows k u M (gridCopies M i) (bandK M i) p d j A H D X Y)

def splitOut (n M p d j : ℕ) :=
  taps p M j fun i =>
    cutBank (n+reserve M p d*i) M (gridCopies M i) (bandK M i) p d j

theorem split_safe (hu : u+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hh : Available n (2*M) 2 H) (hd : Available n (2*M) (QueryKey.bits d) D)
    (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y) (hj : j ≤ d) :
    Live n (timeline M p d) (splitRows n u M p d j A H D X Y) := by
  unfold splitRows timeline
  apply rows_safe
  intro i _
  have h := Nat.le_add_right n (reserve M p d*i)
  exact cut_safe (hu.trans h) (raiseBank ha h) (raiseBank hh h) (raiseBank hd h)
    (hx.weaken h) (hy.weaken h) hj _ _

theorem split_before (n p : ℕ) (hm : 0 < M) (hj : j ≤ d) :
    Accepts (n+timeline M p d) (used p M j) (splitOut n M p d j) := by
  unfold splitOut timeline
  apply taps_safe
  intro i hi
  exact raiseBank (cut_before _ _ _ _ _ _ _) (within n hi (cut_rate hm le_rfl hj p))

theorem split_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M) (hj : 0 < j)
    (hd : j ≤ d) (s : Bool → ℝ) (hu : FixedPair v u)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hh : Carries v H (notices d j (signAt o rs ∘ e) z)) (hw : Carries v D (shifts z (x ∘ e)))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    (h : Runs n (timeline M p d) (splitRows n u M p d j A H D X Y) v) :
    Seen v (splitOut n M p d j) (payload (cutBits p s e o rs m z x)) 0 (perAlphabet M j) := by
  unfold splitOut
  apply taps_seen
  intro i hi r hr'
  have hb : gridCopies M i ≤ 4*M / bandK M i := le_rfl
  unfold timeline splitRows at h
  have hg := rows_run h i hi (cut_rate hm hb hd p)
  exact cut_run hl hs hx hz hr (bandK_mem M i) hb hj hd s hu ha hh hw ht ht' hg ⟨r,hr'⟩

section
open A2TM EffectiveLibraryBits
variable {M n u p d j : ℕ → ℕ} {A H D : ℕ → DataBank} {X Y : ℕ → ℕ → ℕ}

theorem splitRows_fast (hn : Fast n) (hu : Fast u) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (hj : Fast j) (ha : BinaryBank A) (hh : BinaryBank H)
    (hw : BinaryBank D) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => splitRows (n q) (u q) (M q) (p q) (d q) (j q) (A q)
      (H q) (D q) (X q) (Y q)) := by
  unfold splitRows
  apply rows_fast hn (reserve_fast hm hp hd)
  · intro i hi
    exact cutCost_fast hm (gridCopies_fast hm hi) (bandK_fast hm hi) hp hd hj
  · intro i k hi hk l hl
    exact cutRows_fast hk hu hm (gridCopies_fast hm hi) (bandK_fast hm hi) hp hd hj
      ha hh hw hx hy hl

theorem splitOut_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    TableBits (fun q => splitOut (n q) (M q) (p q) (d q) (j q)) := by
  unfold splitOut
  apply taps_fast hp hm hj
  intro i hi r hr l hl
  exact cutBank_fast (nplus hn (nprod (reserve_fast hm hp hd) hi)) hm
    (gridCopies_fast hm hi) (bandK_fast hm hi) hp hd hj hr hl

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse Block
section

/-! One time slot per signed capacity, followed by a scan across all
slots for each site. The reserved space is independent of the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading.Rack
open A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast)
open scoped Classical

def backCount (M p d : ℕ) :=
  reserve M p d * entryCount M + sweepCount M (Nat.clog 2 d)
def base (n M p d k : ℕ) := n+reserve M p d*k
def backFlag (n M p d : ℕ) := sweepFlag (base n M p d (entryCount M)) M (Nat.clog 2 d)
def backWord (n M p d : ℕ) := sweepWord (base n M p d (entryCount M)) M (Nat.clog 2 d)
def blockRows (n M p d : ℕ) (T : ℕ → ℕ) (H : ℕ → ℕ → ℕ → Step)
    (F : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ → DataBank) :=
  concatAt (reserve M p d * entryCount M) (rows n (reserve M p d) T H)
    (sweepRows (base n M p d (entryCount M)) M (Nat.clog 2 d)
      (fun k => F k (base n M p d k)) (fun k => Y k (base n M p d k)))

theorem back_before (n M p d : ℕ) :
    Accepts (n+backCount M p d) (2*M) (backFlag n M p d) ∧
    Available (n+backCount M p d) (2*M) (Nat.clog 2 d) (backWord n M p d) := by
  rw [backCount,← Nat.add_assoc]
  exact sweep_before _ _ _

variable {n M p d : ℕ} {v : ℕ → Bool}
    {T : ℕ → ℕ} {H : ℕ → ℕ → ℕ → Step} {F : ℕ → ℕ → ℕ → ℕ} {Y : ℕ → ℕ → DataBank}

theorem block_safe (ht : ∀ k, T k ≤ reserve M p d)
    (hs : ∀ k < entryCount M, Live (base n M p d k) (T k) (H k (base n M p d k)))
    (hb : ∀ k < entryCount M,
      let a := base n M p d k
      Accepts (a+T k) (2*M) (F k a) ∧ Available (a+T k) (2*M) (Nat.clog 2 d) (Y k a)) :
    Live n (backCount M p d) (blockRows n M p d T H F Y) :=
  concat_safe (rows_safe hs) (sweep_safe
    (fun k hk => ((hb k hk).1).weaken (within n hk (ht k)))
    (fun k hk => RegisterLoading.raiseBank (hb k hk).2 (within n hk (ht k))))

theorem block_run {P : Prop} [Decidable P] {K : ℕ} {c : Bool} {x : Bits (Nat.clog 2 d)}
    (h : Runs n (backCount M p d) (blockRows n M p d T H F Y) v) (i : Fin (2*M))
    (ht : ∀ k, T k ≤ reserve M p d) (hk : K ∈ QueryCapacity.buckets M)
    (hr : ∀ k < entryCount M,
      let a := base n M p d k
      Runs a (T k) (H k a) v →
        (v (F k a i.val) = true ↔ P ∧ K = entryK M k ∧ c = entrySide k) ∧
        (v (F k a i.val) = true → Reads v (Y k a i.val) x)) :
    (v (backFlag n M p d i.val) = true ↔ P) ∧
    Reads v (backWord n M p d i.val) (if P then x else NandCompiler.zeros (Nat.clog 2 d)) := by
  obtain ⟨ha,hb⟩ := concat_run h
  exact sweep_run (c:=c) hb i hk (fun k hk' => hr k hk' (rows_run ha k hk' (ht k)))

section
variable {n M p d k : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {H : ℕ → ℕ → ℕ → ℕ → Step}
    {F : ℕ → ℕ → ℕ → ℕ → ℕ} {Y : ℕ → ℕ → ℕ → DataBank}

theorem backCount_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => backCount (M q) (p q) (d q)) :=
  nplus (nprod (reserve_fast hm hp hd) (entryCount_fast hm)) (sweepCount_fast hm (clog_fast.comp hd))
theorem base_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => base (n q) (M q) (p q) (d q) (k q)) :=
  nplus hn (nprod (reserve_fast hm hp hd) hk)
theorem backFlag_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    TableBits (fun q => backFlag (n q) (M q) (p q) (d q)) :=
  sweepFlag_fast (base_fast hn hm hp hd (entryCount_fast hm)) hm (clog_fast.comp hd)
theorem backWord_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    BinaryBank (fun q => backWord (n q) (M q) (p q) (d q)) :=
  sweepWord_fast (base_fast hn hm hp hd (entryCount_fast hm)) hm (clog_fast.comp hd)
theorem blockRows_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d)
    (ht : TableBits T)
    (hh : ∀ {k a : ℕ → ℕ}, Fast k → Fast a → TableRows (fun q => H q (k q) (a q)))
    (hf : ∀ {k a : ℕ → ℕ}, Fast k → Fast a → TableBits (fun q => F q (k q) (a q)))
    (hy : ∀ {k a : ℕ → ℕ}, Fast k → Fast a → BinaryBank (fun q => Y q (k q) (a q))) :
    TableRows (fun q => blockRows (n q) (M q) (p q) (d q) (T q) (H q) (F q) (Y q)) := by
  intro i hi
  have hs := reserve_fast hm hp hd
  have he := entryCount_fast hm
  apply concat_fast (nprod hs he) (rows_fast (R:=H) hn hs ht hh) _ hi
  apply sweepRows_fast (base_fast hn hm hp hd he) hm (clog_fast.comp hd)
  · exact fun {_} hk => hf hk (base_fast hn hm hp hd hk)
  · exact fun {_} hk => hy hk (base_fast hn hm hp hd hk)

end
end FourierSchur.OrderingInverse

end
end

-- Register Loading Round
section

/-! The complete turn table with the same compact layout as the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks Input len)
open InteractionLayerRoute (fullBits)
open ElementaryFixed (quant)
variable {S : Type} {n z p d w M : ℕ} {A Y : DataBank} {T : ℕ → ℕ}
    {v : ℕ → Bool}

def roundRows (n z M p d : ℕ) (A : DataBank) (T : ℕ → ℕ) (Y : DataBank) :=
  rows n (reserve M p d)
    (fun i => turnCount M (gridCopies M i) (bandK M i) p d)
    (fun i k => turnRows k z M (gridCopies M i) (bandK M i) p d A T Y)

def roundOut (n z M p d : ℕ) :=
  taps p M d fun i =>
    turnCell (n+reserve M p d*i) z M (gridCopies M i) (bandK M i) p d

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (ht : Accepts n (2*p+4) T) (hy : Available n (2*M) (Nat.clog 2 d) Y)
include hz ha ht hy

theorem round_safe :
    Live n (timeline M p d) (roundRows n z M p d A T Y) := by
  unfold roundRows timeline
  apply rows_safe
  intro i _
  have h := Nat.le_add_right n (reserve M p d*i)
  exact turn_safe (hz.trans h) (raiseBank ha h) (ht.weaken h) (raiseBank hy h) _ _

theorem round_before (hm : 0 < M) :
    Accepts (n+timeline M p d) (used p M d) (roundOut n z M p d) := by
  unfold roundOut timeline
  apply taps_safe
  intro i hi
  have h := Nat.le_add_right n (reserve M p d*i)
  exact raiseBank (turn_before (hz.trans h) (raiseBank ha h) (ht.weaken h) (raiseBank hy h)
    (gridCopies M i) (bandK M i)) (within n hi (turn_rate hm le_rfl p d))

end

theorem round_run (q : Input (2*M) w) (hm : 0 < M) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (t : ℝ) (e : Fin (2*M) ≃ S) (x : S → Fin d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (ht : Reads v T (code (quant p t))) (hy : ∀ i : Fin (2*M), Reads v (Y i.val) (code (x (e i))))
    (hr : Runs n (timeline M p d) (roundRows n z M p d A T Y) v) :
    Seen v (roundOut n z M p d)
      (payload (fullBits p (fun _ => t) q e ⟨0,hd⟩ (fun _ => false) x)) 0 (perAlphabet M d) := by
  unfold roundOut
  apply taps_seen
  intro i hi r hr'
  have hl : gridCopies M i ≤ 4*M / bandK M i := le_rfl
  unfold timeline roundRows at hr
  have hu := rows_run hr i hi (turn_rate hm hl p d)
  have ht' := turn_run q (bandK_mem M i) (hl.trans (Nat.div_le_self _ _)) (quant p t)
    (x ∘ e) hz ha ht hy hu ⟨r,hr'⟩
  rw [turn_eq hd hq (bandK_mem M i) _ hr' t e x] at ht'
  exact ht'

section
open A2TM EffectiveLibraryBits
variable {M n z p d : ℕ → ℕ} {A Y : ℕ → DataBank} {T : ℕ → ℕ → ℕ}

theorem roundRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (ha : BinaryBank A) (ht : TableBits T) (hy : BinaryBank Y) :
    TableRows (fun q => roundRows (n q) (z q) (M q) (p q) (d q) (A q) (T q) (Y q)) := by
  unfold roundRows
  apply rows_fast hn (reserve_fast hm hp hd)
  · intro i hi
    exact turnCount_fast hm (gridCopies_fast hm hi) (bandK_fast hm hi) hp hd
  · intro i k hi hk l hl
    exact turnRows_fast hk hz hm (gridCopies_fast hm hi) (bandK_fast hm hi) hp hd ha ht hy hl

theorem roundOut_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    TableBits (fun q => roundOut (n q) (z q) (M q) (p q) (d q)) := by
  unfold roundOut
  apply taps_fast hp hm hd
  intro i hi r hr l hl
  exact turnCell_fast (nplus hn (nprod (reserve_fast hm hp hd) hi)) hz hm
    (gridCopies_fast hm hi) (bandK_fast hm hi) hp hd hr hl

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Circuit Printer Planes Run
section

/-! At each visit the same public orientation is applied on the full
stored vector. Error accumulates over actual visits and bit positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open QueryPhysical (Library accuracy)
open RetainedRegisters (clock)
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least Accurate lanes prec)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerGeneral (packed TurnLayout CutLayout)
open SchurControl (store)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z s : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a}

open MainPhysical.Digital (Raw)
open InteractionLayerGeneral (plane advance sweep at_visit output_step stream_run)
open RegisterBus.Schedule (node Good)
open PhaseLogCalls (Query)
open InteractionLayerLedger (reflect)

omit [Fintype J] [Timing] in
theorem time_scale {h : ℝ} (hh : h ∈ Set.Icc (-1:ℝ) 0) (j : J) (hj : |RetainedRegisters.clock τ j| ≤ 1) :
    h * RetainedRegisters.clock τ j ∈ Set.Icc (-1:ℝ) 0 := by
  have hp : 0 ≤ RetainedRegisters.clock τ j := by
    unfold clock RetainedRegisters.frac
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact (RetainedRegisters.fraction i).1
    · exact le_rfl
  rw [abs_of_nonneg hp] at hj
  exact ⟨hh.1.trans (by nlinarith [hh.2]),mul_nonpos_of_nonpos_of_nonneg hh.2 hp⟩

namespace Config

variable [Nonempty (Fin d)] {u : ℕ → ℝ}
  (h : Config V B lib N M d w D α β G R t a δ)
include h

theorem visit (hτ : Function.Injective τ) (hb : ∀ j, |RetainedRegisters.clock τ j| ≤ 1)
    (hu : Good funded u) (hab : α ≤ β)
    (hh : let z := -((α:ℝ)/β); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power)
    (x : Raw J M d)
    (hw : ∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (hx : ‖register τ h.hd x (fun _ => 0)‖ ≤ 1) (r : ℕ) (hr : r < visitCount N) :
    let F := sweep (item V B u t a) Timing.power (Planes.exponent t)
    let state := fun p => play τ h.hd x (history N (-((α:ℝ)/β)) (RetainedRegisters.clock τ) p)
    step (issue F (request N M d w D α β) r) (state r) (state (r+1))
      (defect N M d D a Timing.power δ) := by
  intro F state
  have hn := h.hn
  have hd := h.labels
  let z := -((α:ℝ)/β)
  let i := indexI (pLevel N) r
  let j := indexJ (pLevel N) r
  let q := queryAt (PhaseTaylorSchedule.cuts z (nLevel N)) (nLevel N+1) (pLevel N) r
  let v : J → UnitInput M d w := fun _ => vacuum M d w h.hd
  let y : J → FullFamily M d (UnitInput M d w) := frameAt x (history N z (RetainedRegisters.clock τ) r)
  have hp : 0 < pLevel N - 1 := by unfold pLevel; rw [Nat.add_sub_cancel]; positivity
  have hj : j < pLevel N := (Nat.mod_lt _ hp).trans_le (Nat.sub_le _ _)
  obtain ⟨hq,hnext⟩ := at_visit (by omega : 0 < N) hr z
  have hc := (InteractionLayerGeneral.current (M:=M) (w:=w) hd hh q hq).1
  have ht := fun l => time_scale (τ:=τ) (h:=z) ⟨hh.1,hh.2.1⟩ l (hb l)
  obtain ⟨hs,hnorm⟩ := entrance hd hτ (RetainedRegisters.clock τ) ht q hq x hw hx v
  have hs' := h.execute hτ hb hu hab i j hj hc
    (starting (RetainedRegisters.clock τ) q y) (fun l => reflect q.conjugate (weights x l)) v hs hnorm
  have he := orient h.hd q (RetainedRegisters.clock τ) (weights x) y v hs'
  have ha : ending (RetainedRegisters.clock τ) q y = frameAt x (history N z (RetainedRegisters.clock τ) (r+1)) := by
    funext l
    rw [frameAt,next_call _ hnext,output_step]
    rfl
  rw [ha] at he
  simp only [issue,reqN_request]
  exact he

theorem play_step (hτ : Function.Injective τ) (hb : ∀ j, |RetainedRegisters.clock τ j| ≤ 1)
    (hu : Good funded u) (hab : α ≤ β)
    (hh : let z := -((α:ℝ)/β); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power)
    (x : Raw J M d)
    (hw : ∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (hx : ‖register τ h.hd x (fun _ => 0)‖ ≤ 1) :
    let q := Nat.pair (request N M d w D α β) a
    let v := digital V B u t Timing.power (Planes.exponent t) q
    let f := fun j => -((α:ℝ)/β) * RetainedRegisters.clock τ j
    step v (register τ h.hd x (fun _ => 0)) (register τ h.hd x f) (Real.exp (-3*N)) := by
  intro q v f
  let y := fun p => play τ h.hd x (history N (-((α:ℝ)/β)) (RetainedRegisters.clock τ) p)
  let l := request N M d w D α β
  let F := issue (sweep (item V B u t a) Timing.power (Planes.exponent t)) l
  have hv : v = stream (M*N^Planes.exponent t) (visitCount N) F := by
    simp only [v,q,digital_pair,InteractionLayerGeneral.script,F,l,reqN_request,reqM_request]
  have h₀ : y 0 = register τ h.hd x (fun _ => 0) := by
    have hzero : history N (-((α:ℝ)/β)) (RetainedRegisters.clock τ) 0 = (fun _ => []) := by
      funext j
      exact List.take_zero
    unfold y
    rw [hzero]
    exact play_zero τ h.hd x
  have h₁ : y (visitCount N) = play τ h.hd x (fun j => phaseList N (f j)) := by
    unfold y
    apply congrArg (play τ h.hd x)
    funext j
    exact List.take_of_length_le (phaseList_count N (f j)).le
  have hn := h.hn
  have he := play_error hτ (by omega : 1 ≤ N) h.labels h.sites_bound h.bound x f
    (fun j => time_scale (τ:=τ) ⟨hh.1,hh.2.1⟩ j (hb j)) hx
  rw [← h₁] at he
  have hF (r : ℕ) : (F r).1 ≤ M*N^Planes.exponent t+1 :=
    (InteractionLayerGeneral.issue_width (item V B u t a) Timing.power (Planes.exponent t) N M d w D α β r).le
  have hp := stream_run (f:=F) (r:=visitCount N)
    (ε:=defect N M d D a Timing.power δ) y h.room
    (fun r hr => ⟨hF r,h.visit hτ hb hu hab hh x hw hx r hr⟩)
  rw [hv,← h₀]
  obtain ⟨hroom,hstep⟩ := hp
  refine ⟨hroom,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad hroom (y (visitCount N))) _).trans ?_
  refine le_trans (add_le_add hstep ?_) (defect_bound h.installed h.visits h.budget
    h.length h.sites_bound h.bound h.hd h.letters)
  erw [← map_sub,LinearIsometry.norm_map]
  exact he

end Config

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Stage
section

/-! Selecting an alphabet by its actual interval width, then preparing
every capacity. The sign of each pulse comes from the length panel. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks len)
open InteractionLayerRoute (Keys shifts times)
open InteractionLayerEvolve (fiber signAt cutBits decode_site)
open QueryKey (Layer Static bits keyBits)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open CircuitPrinter.Channel
variable {S : Type} [Fintype S] [DecidableEq S] {n u M j d m p : ℕ}
    {A Q D : DataBank} {F X Y : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def stageFee (M p d : ℕ) := noticeCount (2*M) d + timeline M p d
def stageRows (n u M p d j : ℕ) (Q A D : DataBank) (F X Y : ℕ → ℕ) :=
  concatAt (noticeCount (2*M) d) (noticeRows n (2*M) d j Q)
    (splitRows (n+noticeCount (2*M) d) u M p d j A (noticeBank n d F) D X Y)
def stageOut (n M p d j : ℕ) := splitOut (n+noticeCount (2*M) d) M p d j

theorem stage_safe (hu : u+2 ≤ n) (hq : Available n (2*M) (keyBits (2*M) d+1) Q)
    (ha : Available n (2*M) (markWidth (2*M)) A) (hd : Available n (2*M) (QueryKey.bits d) D)
    (hf : Accepts n (2*M) F) (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y) (hj : j ≤ d) :
    Live n (stageFee M p d) (stageRows n u M p d j Q A D F X Y) := by
  have h := Nat.le_add_right n (noticeCount (2*M) d)
  exact concat_safe (notice_safe hq j) (split_safe (hu.trans h) (raiseBank ha h)
    (notice_before hf d) (raiseBank hd h) (hx.weaken h) (hy.weaken h) hj)

theorem stage_before (n p : ℕ) (hm : 0 < M) (hj : j ≤ d) :
    Accepts (n+stageFee M p d) (used p M j) (stageOut n M p d j) := by
  rw [stageFee,← Nat.add_assoc]
  exact split_before _ _ hm hj

theorem stage_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M) (hj : 0 < j)
    (hd : j ≤ d) (s : Bool → ℝ) (hu : FixedPair v u)
    (hq : ∀ i : Fin (2*M), Reads v (Q i.val) (code (z i)))
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hw : Carries v D (shifts z (x ∘ e)))
    (hf : ∀ i : Fin (2*M), v (F i.val) = signAt o rs (e i))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    (h : Runs n (stageFee M p d) (stageRows n u M p d j Q A D F X Y) v) :
    Seen v (stageOut n M p d j) (payload (cutBits p s e o rs m z x)) 0 (perAlphabet M j) := by
  obtain ⟨hn,hb⟩ := concat_run h
  exact split_run hl hs hx hz hr hm hj hd s hu ha
    (notice_run (x:=z) (neg:=signAt o rs ∘ e) hq (decode_site hx) hf hd hn) hw ht ht' hb

section
open A2TM EffectiveLibraryBits
variable {M n u p d j : ℕ → ℕ} {A Q D : ℕ → DataBank} {F X Y : ℕ → ℕ → ℕ}

theorem stageFee_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => stageFee (M q) (p q) (d q)) :=
  nplus (noticeCount_fast (nprod (fast_const 2) hm) hd) (timeline_fast hm hp hd)

theorem stageOut_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    TableBits (fun q => stageOut (n q) (M q) (p q) (d q) (j q)) :=
  fun {_} hi => splitOut_fast (nplus hn (noticeCount_fast (nprod (fast_const 2) hm) hd))
    hm hp hd hj hi

theorem stageRows_fast (hn : Fast n) (hu : Fast u) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (hj : Fast j) (hq : BinaryBank Q) (ha : BinaryBank A)
    (hw : BinaryBank D) (hf : TableBits F) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => stageRows (n q) (u q) (M q) (p q) (d q) (j q) (Q q)
      (A q) (D q) (F q) (X q) (Y q)) := by
  have he := nprod (fast_const 2) hm
  have h := noticeCount_fast he hd
  intro i hi
  exact concat_fast h (noticeRows_fast hn he hd hj hq)
    (splitRows_fast (nplus hn h) hu hm hp hd hj ha (noticeBank_fast hn hd hf) hw hx hy) hi

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse
section

/-! Inverse loading for one cut alphabet across *all* signed capacities.
The output is the original digit in the global alphabet, or zero off
the selected group. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.OrderingInverse
open Model SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth)
open InteractionLayerRoute (Keys parts)
open InteractionLayerNext
open InteractionLayerNext.Slot (payload perAlphabet used)
open InteractionLayerUnpack (groupAt)
open InteractionLayerEvolve (fiber cutBits)
open QueryScan (marks len)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle keyBits)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open RegisterLoading (price extent raiseBank)
open RegisterLoading.Rack (reserve Seen)
open CircuitPrinter
variable {n z a M j p d m : ℕ} {A X : DataBank} {R : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def cutRows (n z a M p d j : ℕ) (R : ℕ → ℕ) (A X : DataBank) :=
  blockRows n M p d (fun k => Channel.returnCount M (entryK M k) j d)
    (fun k u => Channel.returnRows u z M (entryK M k) j d p A (slotBank R a p M j k) X (entrySide k))
    (fun k u => Channel.returnFlag u M (entryK M k) j d)
    (fun k u => Channel.returnBank u M (entryK M k) j d)

theorem cut_rate (hm : 0 < M) (hj : j ≤ d) (p k : ℕ) :
    Channel.returnCount M (entryK M k) j d ≤ reserve M p d := by
  let s := extent M (2*p+4+QueryKey.bits d)
  have h := Channel.return_rate (s:=s) (j:=j) (K:=entryK M k) (d:=d) hm
    (by have := Nat.clog_mono_right 2 hj; unfold s extent QueryKey.bits; omega)
    (by unfold s extent; omega)
  exact h.trans ((Nat.mul_le_mul_right _ (by decide : 22 ≤ 26)).trans (Nat.le_add_right _ _))

theorem cut_safe (hm : 0 < M) (hj : j ≤ d) (hz : z+2 ≤ n)
    (ha : Available n (2*M) (markWidth (2*M)) A)
    (hr : Accepts n (used p M j) (fun b => R (a+b)))
    (hx : Available n (2*M) (keyBits (2*M) d+1) X) :
    Live n (backCount M p d) (cutRows n z a M p d j R A X) := by
  refine block_safe (cut_rate hm hj p) ?_ (fun _ _ => Channel.return_before _ _ _ _ _)
  intro k hk
  have ht := Nat.le_add_right n (reserve M p d*k)
  exact Channel.return_safe (hz.trans ht) (raiseBank ha ht)
    (raiseBank (slot_safe hr hk) ht) (raiseBank hx ht) _

def active (d j : ℕ) (q : Keys (2*M) d) (i : Fin (2*M)) :=
  (q i).1 ≠ QueryKey.idle d i ∧ (parts d q i).2.2.toNat - (parts d q i).2.1.toNat = j

theorem cut_run (hm : 0 < M) (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ)
    (hj : 0 < j) (hjd : j ≤ d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hb : Seen v R (payload (cutBits p s e Prod.fst rs m q x)) a (perAlphabet M j))
    (hX : ∀ i : Fin (2*M), Reads v (X i.val) (BitCircuit.code (q i)))
    (hr : Runs n (backCount M p d) (cutRows n z a M p d j R A X) v)
    (i : Fin (2*M)) :
    (v (backFlag n M p d i.val) = true ↔ active d j q i) ∧
    Reads v (backWord n M p d i.val)
      (if active d j q i then BitCircuit.code (x (e i)) else NandCompiler.zeros (Nat.clog 2 d)) := by
  refine block_run (c:=(q i).2) hr i (cut_rate hm hjd p) (InteractionLayerRoute.allotted hq i).1 ?_
  intro k hk
  intro a' h
  obtain ⟨hf,hw⟩ := Channel.return_run hl hs hx hq hu s (bandK_mem M (k/2)) hj hjd hz ha
    (slot_seen hb hk) hX (entrySide k) h i
  refine ⟨hf.trans ?_,hw⟩
  simp only [groupAt,Prod.mk.injEq,active,entryK]
  tauto

section
variable {n z a M p d j : ℕ → ℕ} {R : ℕ → ℕ → ℕ} {A X : ℕ → DataBank}

theorem cutRows_fast (hn : Fast n) (hz : Fast z) (ha : Fast a) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (hj : Fast j) (hr : TableBits R) (hA : BinaryBank A) (hX : BinaryBank X) :
    TableRows (fun q => cutRows (n q) (z q) (a q) (M q) (p q) (d q) (j q) (R q) (A q) (X q)) := by
  unfold cutRows
  apply blockRows_fast hn hm hp hd
  · exact fun {_} hk => Channel.returnCount_fast hm (entryK_fast hm hk) hj hd
  · exact fun {_ _} hk hu => Channel.returnRows_fast hu hz hm (entryK_fast hm hk) hj hd hp hA
      (slotBank_fast hr ha hp hm hj hk) hX (entrySide_fast hk)
  · exact fun {_ _} hk hu => Channel.returnFlag_fast hu hm (entryK_fast hm hk) hj hd
  · exact fun {_ _} hk hu => Channel.returnBank_fast hu hm (entryK_fast hm hk) hj hd
end

end FourierSchur.OrderingInverse

end
end

-- Ordering Inverse Turn
section

/-! All signed buckets of a turn are read in one fixed row program.
In particular every site is recovered, including sites in zero-time jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth)
open InteractionLayerRoute (fullBits)
open InteractionLayerNext
open InteractionLayerNext.Slot (payload perAlphabet used)
open QueryScan (marks len Input)
open RegisterLoading (price extent raiseBank restoreCost restoreRows restoreFlag restoreWord)
open RegisterLoading.Rack (reserve Seen)
open CircuitPrinter
variable {S : Type} {n z a M p d w : ℕ} {A : DataBank} {R : ℕ → ℕ} {v : ℕ → Bool}
    {q : Input (2*M) w}

def turnRows (n z a M p d : ℕ) (R : ℕ → ℕ) (A : DataBank) :=
  blockRows n M p d (fun k => restoreCost M (entryK M k) d)
    (fun k u => restoreRows u z M (entryK M k) d p A (slotBank R a p M d k) (entrySide k))
    (fun k u => restoreFlag u M (entryK M k) d)
    (fun k u => restoreWord u M (entryK M k) d)

theorem turn_rate (hm : 0 < M) (p d k : ℕ) :
    restoreCost M (entryK M k) d ≤ reserve M p d := by
  let s := extent M (2*p+4+QueryKey.bits d)
  have h := RegisterLoading.gather_rate (s:=s) (b:=Nat.clog 2 d) (K:=entryK M k) hm
    (Nat.div_le_self (4*M) _) (Nat.div_mul_le_self _ _) (by unfold s extent QueryKey.bits; omega)
  unfold restoreCost
  change _ ≤ 26*price M s + _
  omega

theorem turn_safe (hm : 0 < M) (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hr : Accepts n (used p M d) (fun b => R (a+b))) :
    Live n (backCount M p d) (turnRows n z a M p d R A) := by
  refine block_safe (turn_rate hm p d) ?_ ?_
  · intro k hk
    have ht := Nat.le_add_right n (reserve M p d*k)
    exact RegisterLoading.restore_safe (hz.trans ht) (raiseBank ha ht)
      (raiseBank (slot_safe hr hk) ht) _
  · intro k hk
    have ht := Nat.le_add_right n (reserve M p d*k)
    exact RegisterLoading.restore_before (hz.trans ht) (raiseBank ha ht) (raiseBank (slot_safe hr hk) ht)

theorem turn_run (hm : 0 < M) (hq : ∀ i, len q i ≤ M) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d)
    (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hb : Seen v R (payload (fullBits p s q e blank neg x)) a (perAlphabet M d))
    (hr : Runs n (backCount M p d) (turnRows n z a M p d R A) v)
    (i : Fin (2*M)) :
    v (backFlag n M p d i.val) = true ∧
    Reads v (backWord n M p d i.val) (BitCircuit.code (x (e i))) := by
  have h := block_run (P:=True) (c:=(q i).2) (x:=BitCircuit.code (x (e i)))
    hr i (turn_rate hm p d) (InteractionLayerRoute.allotted hq i).1
  simp only [iff_true,if_true] at h
  apply h
  intro k hk
  intro h'
  obtain ⟨hf,hw⟩ := turn_one hq s e blank neg x (bandK_mem M (k/2)) hz ha
    (slot_seen hb hk) (entrySide k) h' i
  exact ⟨hf.trans (by simp [InteractionLayerReturn.arm,entryK]),hw⟩

section
variable {n z a M p d : ℕ → ℕ} {R : ℕ → ℕ → ℕ} {A : ℕ → DataBank}

theorem turnRows_fast (hn : Fast n) (hz : Fast z) (ha : Fast a) (hm : Fast M)
    (hp : Fast p) (hd : Fast d) (hr : TableBits R) (hA : BinaryBank A) :
    TableRows (fun q => turnRows (n q) (z q) (a q) (M q) (p q) (d q) (R q) (A q)) := by
  unfold turnRows
  apply blockRows_fast hn hm hp hd
  · exact fun {_} hk => Channel.rawCost_fast hm (entryK_fast hm hk) hd
  · exact fun {_ _} hk hu => Channel.rawRows_fast hu hz hm (entryK_fast hm hk) hd hp hA
      (slotBank_fast hr ha hp hm hd hk) (entrySide_fast hk)
  · exact fun {_ _} hk hu => Channel.rawFlag_fast hu hm (entryK_fast hm hk) hd
  · exact fun {_ _} hk hu => Channel.rawWord_fast hu hm (entryK_fast hm hk) hd
end

end FourierSchur.OrderingInverse

end
end

-- Circuit Printer Planes All
section

/-! One binary printer and one choice of all clock approximants serve
the entire domain of requests. Both tariffs and the action refer to
the very same circuit produced by the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open InteractionLayerGeneral (amount Calls)
open RegisterBus.Schedule (Timing)
open InteractionLayerShare (Positive)
open MainPhysical.Digital (Raw)
open RetainedRegisters (clock)
open scoped Classical
variable [Timing] {V B : Family}

attribute [local irreducible] digital Order.compactSize register

theorem implemented (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u : ℕ → ℝ,
      RegisterBus.Schedule.Good funded u ∧ A2TM.Exact u ∧
      Printed (digital V B u t Timing.power (exponent t)) ∧
      ∀ {lib : QueryPhysical.Library} {N M d w D α β G R a : ℕ} {δ : ℝ}
        [Nonempty (Fin d)]
        (h : Config V B lib N M d w D α β G R t a δ),
        α ≤ β →
        (let z := -((α:ℝ)/β); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power) →
        let y := amount Timing.power (exponent t)
        let q := Nat.pair (request N M d w D α β) a
        let c := digital V B u t Timing.power (exponent t) q
        ∃ hn : a + Order.compactSize M d ≤ c.1,
          Calls V lib N M d D G (M*N^y) δ c ∧
          (∃ l, Trace V lib N M d D (M*N^y) (cap M D N y) c l) ∧
          ∀ {J : Type} [Fintype J] {τ : J → Bits a}, Function.Injective τ →
            (∀ j, |clock τ j| ≤ 1) → ∀ x : Raw J M d,
            (∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
              w < Tableaux.width p.1.val → x.2 k j p = 0) →
            ‖register τ h.hd x (fun _ => 0)‖ ≤ 1 →
            let f := fun j => -((α:ℝ)/β) * clock τ j
            ‖run c.2 (ReachPad hn (register τ h.hd x (fun _ => 0))) -
              ReachPad hn (register τ h.hd x f)‖ ≤ Real.exp (-3*N) := by
  obtain ⟨u,hu,he,_⟩ := RetainedRegisters.Address.generated
  refine ⟨u,hu,he,digital_printed hv hb he t Timing.power (exponent t),?_⟩
  intro lib N M d w D α β G R a δ inst h hab hh y q c
  have hn : a + Order.compactSize M d ≤ c.1 := by
    have hwidth : c.1 = M*N^exponent t+1 :=
      digital_width V B u t Timing.power (exponent t) N M d w D α β a
    rw [hwidth]
    exact h.room
  have hc := h.digital_trace u
  refine ⟨hn,hc.1,hc.2,?_⟩
  intro J i τ hτ ht x hw hx f
  have hrun : step c (register τ h.hd x (fun _ => 0)) (register τ h.hd x f)
      (Real.exp (-3*N)) := h.play_step hτ ht hu hab hh x hw hx
  exact hrun.choose_spec

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Pair
section

/-! Joining two physical alphabets with their spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks len)
open InteractionLayerRoute (Keys shifts times)
open InteractionLayerEvolve (fiber signAt cutBits decode_site)
open QueryKey (Layer Static bits keyBits)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open CircuitPrinter.Channel
variable {S : Type} [Fintype S] [DecidableEq S] {n u M f g d m p t : ℕ}
    {A Q D : DataBank} {F X Y Z : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def pairRows (n u M p d f g : ℕ) (Q A D : DataBank) (F X Y : ℕ → ℕ) :=
  concatAt (stageFee M p d) (stageRows n u M p d f Q A D F X Y)
    (stageRows (n+stageFee M p d) u M p d g Q A D F X Y)

def pairOut (n M p d f g : ℕ) (Z : ℕ → ℕ) :=
  links p M f g (stageOut n M p d f) (stageOut (n+stageFee M p d) M p d g) Z

def pairFee (M p d : ℕ) := stageFee M p d + stageFee M p d

theorem pair_safe (hu : u+2 ≤ n) (hq : Available n (2*M) (keyBits (2*M) d+1) Q)
    (ha : Available n (2*M) (markWidth (2*M)) A) (hd : Available n (2*M) (QueryKey.bits d) D)
    (hf : Accepts n (2*M) F) (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y)
    (h₁ : f ≤ d) (h₂ : g ≤ d) :
    Live n (pairFee M p d) (pairRows n u M p d f g Q A D F X Y) := by
  have h := Nat.le_add_right n (stageFee M p d)
  exact concat_safe (stage_safe hu hq ha hd hf hx hy h₁)
    (stage_safe (hu.trans h) (raiseBank hq h) (raiseBank ha h)
      (raiseBank hd h) (hf.weaken h) (hx.weaken h) (hy.weaken h) h₂)

theorem pair_before (p : ℕ) (hm : 0 < M) (h₁ : f ≤ d) (h₂ : g ≤ d) (hz : Accepts n t Z) :
    Accepts (n+pairFee M p d) (Slot.span p t (orderedTable M (two f g))) (pairOut n M p d f g Z) := by
  rw [pairFee,← Nat.add_assoc]
  exact links_before ((stage_before n p hm h₁).weaken (Nat.le_add_right _ _))
    (stage_before _ p hm h₂) (hz.weaken (by omega))

theorem pair_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M)
    (h₁ : 0 < f ∧ f ≤ d) (h₂ : 0 < g ∧ g ≤ d) (s : Bool → ℝ) (hu : FixedPair v u)
    (hq : ∀ i : Fin (2*M), Reads v (Q i.val) (code (z i)))
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hw : Carries v D (shifts z (x ∘ e)))
    (hf : ∀ i : Fin (2*M), v (F i.val) = signAt o rs (e i))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    {tag : Model.Bits t} (hv : Reads v Z tag)
    (h : Runs n (pairFee M p d) (pairRows n u M p d f g Q A D F X Y) v) :
    Reads v (pairOut n M p d f g Z)
      (rows₀ p (payload (cutBits p s e o rs m z x)) tag (orderedTable M (two f g))) := by
  obtain ⟨hA,hB⟩ := concat_run h
  exact links_read (stage_run hl hs hx hz hr hm h₁.1 h₁.2 s hu hq ha hw hf ht ht' hA)
    (stage_run hl hs hx hz hr hm h₂.1 h₂.2 s hu hq ha hw hf ht ht' hB) hv

section
open A2TM EffectiveLibraryBits
variable {M n u p d f g : ℕ → ℕ} {A Q D : ℕ → DataBank} {F X Y Z : ℕ → ℕ → ℕ}

theorem pairFee_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => pairFee (M q) (p q) (d q)) :=
  nplus (stageFee_fast hm hp hd) (stageFee_fast hm hp hd)

theorem pairOut_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d)
    (hf : Fast f) (hg : Fast g) (hz : TableBits Z) :
    TableBits (fun q => pairOut (n q) (M q) (p q) (d q) (f q) (g q) (Z q)) := by
  intro i hi
  exact links_fast hp hm hf hg (stageOut_fast hn hm hp hd hf)
    (stageOut_fast (nplus hn (stageFee_fast hm hp hd)) hm hp hd hg) hz hi

theorem pairRows_fast (hn : Fast n) (hu : Fast u) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (h₁ : Fast f) (h₂ : Fast g) (hq : BinaryBank Q) (ha : BinaryBank A)
    (hw : BinaryBank D) (hf : TableBits F) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => pairRows (n q) (u q) (M q) (p q) (d q) (f q) (g q) (Q q)
      (A q) (D q) (F q) (X q) (Y q)) := by
  have h := stageFee_fast hm hp hd
  intro i hi
  exact concat_fast h (stageRows_fast hn hu hm hp hd h₁ hq ha hw hf hx hy)
    (stageRows_fast (nplus hn h) hu hm hp hd h₂ hq ha hw hf hx hy) hi

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse Pair
section

/-! Recover all the original letters of a cut in a single fixed program.
Read the deduplicated pair of compact banks and the retained idle field. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.OrderingInverse
open Model SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth clog_fast)
open InteractionLayerRoute (Keys parts)
open InteractionLayerNext InteractionLayerNext.Slot
open InteractionLayerEvolve (fiber cutBits idleLetter)
open QueryScan (marks len)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle keyBits)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open RegisterLoading (raiseBank)
open RegisterLoading.Rack (Seen secondAt secondAt_fast)
variable {n z M p d m f g : ℕ} {A X Y : DataBank} {R : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def recoverCount (M p d : ℕ) :=
  backCount M p d + (backCount M p d + blendCount (2*M) (Nat.clog 2 d))
def recoverRows (n z M p d m : ℕ) (R : ℕ → ℕ) (A X Y : DataBank) :=
  let f := lowerSize d m
  let g := upperSize d m
  let a := n+backCount M p d
  concatAt (backCount M p d) (cutRows n z 0 M p d f R A X)
    (concatAt (backCount M p d) (cutRows a z (secondAt p M f g) M p d g R A X)
      (blendRows (a+backCount M p d) (Nat.clog 2 d) (backFlag n M p d) (backFlag a M p d)
        (backWord n M p d) (backWord a M p d) Y))
def recovered (n M p d : ℕ) := blendWord (n+backCount M p d+backCount M p d) (Nat.clog 2 d)

theorem recover_before (n M p d : ℕ) :
    Available (n+recoverCount M p d) (2*M) (Nat.clog 2 d) (recovered n M p d) := by
  rw [recoverCount,← Nat.add_assoc,← Nat.add_assoc]
  exact blend_before _ _ _

theorem pair_spans (hr : Accepts n (footprint p (orderedTable M (two f g))) R) :
    Accepts n (used p M f) (fun b => R (0+b)) ∧
    Accepts n (used p M g) (fun b => R (secondAt p M f g+b)) := by
  rw [two_eq] at hr
  by_cases he : f = g
  · subst g
    simp only [if_true,orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      footprint_perAlphabet] at hr
    simpa only [secondAt,if_true,Nat.zero_add] using And.intro hr hr
  · simp only [if_neg he,orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      footprint_append,footprint_perAlphabet] at hr
    rw [secondAt,if_neg he]
    exact ⟨fun b hb => hr _ (by omega),fun b hb => hr _ (by omega)⟩

theorem width_bounds (hd : 0 < d) (m : ℕ) :
    (0 < lowerSize d m ∧ lowerSize d m ≤ d) ∧ (0 < upperSize d m ∧ upperSize d m ≤ d) := by
  have he := Nat.div_le_self d (2^(min m (Nat.clog 2 d)))
  have he' := Nat.div_le_self (d-1) (2^(min m (Nat.clog 2 d)))
  refine ⟨⟨Nat.lt_of_succ_le (le_max_left 1 _),max_le hd he⟩,Nat.succ_pos _,?_⟩
  exact (Nat.succ_le_succ he').trans (le_of_eq (Nat.sub_add_cancel hd))

theorem recover_safe (hm : 0 < M) (hd : 0 < d) (hz : z+2 ≤ n)
    (ha : Available n (2*M) (markWidth (2*M)) A)
    (hr : Accepts n (footprint p (orderedTable M (two (lowerSize d m) (upperSize d m)))) R)
    (hx : Available n (2*M) (keyBits (2*M) d+1) X)
    (hy : Available n (2*M) (Nat.clog 2 (d+1)) Y) :
    Live n (recoverCount M p d) (recoverRows n z M p d m R A X Y) := by
  obtain ⟨hf,hg⟩ := pair_spans hr
  obtain ⟨hf',hg'⟩ := width_bounds hd m
  have h := Nat.le_add_right n (backCount M p d)
  have h' := Nat.le_add_right (n+backCount M p d) (backCount M p d)
  obtain ⟨ha₁,hb₁⟩ := back_before n M p d
  obtain ⟨ha₂,hb₂⟩ := back_before (n+backCount M p d) M p d
  have hy' : Available n (2*M) (Nat.clog 2 d) Y :=
    fun i hi b hb => hy i hi b (hb.trans_le (Nat.clog_mono_right 2 (by omega)))
  exact concat_safe (cut_safe hm hf'.2 hz ha hf hx)
    (concat_safe (cut_safe hm hg'.2 (hz.trans h) (raiseBank ha h) (hg.weaken h) (raiseBank hx h))
      (blend_safe (ha₁.weaken h') ha₂ (raiseBank hb₁ h') hb₂ (raiseBank hy' (h.trans h'))))

theorem active_size (hd : 0 < d) (hm' : m ≤ Nat.clog 2 d) (hl : Level m rs) (hs : Static rs)
    (hx : fiber e rs m q x) (hq : ∀ i, len q i ≤ M) (i : Fin (2*M))
    (hi : (q i).1 ≠ QueryKey.idle d i) :
    active d (lowerSize d m) q i ∨ active d (upperSize d m) q i := by
  obtain ⟨_,_,a,_,hc,_⟩ := InteractionLayerEvolve.recover_site hl hs hx hq i hi
  have he : (parts d q i).2.2.toNat - (parts d q i).2.1.toNat = (rs.get a).1.I.card := hc
  have hm : (rs.get a).1.I.card ∈ InteractionLayerShare.sizes d m := by
    obtain ⟨h,h'⟩ := hl.cells _ (List.get_mem rs a)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (rs.get a).1.I.card)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Finset.card (h' j hj).symm⟩
  rw [sizes_exact hd hm',Finset.mem_insert,Finset.mem_singleton] at hm
  exact hm.imp (fun h => ⟨hi,he.trans h⟩) (fun h => ⟨hi,he.trans h⟩)

theorem recover_run (hm : 0 < M) (hd : 0 < d) (hm' : m ≤ Nat.clog 2 d)
    (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ)
    (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hf : Seen v R (payload (cutBits p s e Prod.fst rs m q x)) 0 (perAlphabet M (lowerSize d m)))
    (hg : Seen v R (payload (cutBits p s e Prod.fst rs m q x))
      (secondAt p M (lowerSize d m) (upperSize d m)) (perAlphabet M (upperSize d m)))
    (hX : ∀ i : Fin (2*M), Reads v (X i.val) (BitCircuit.code (q i)))
    (hY : ∀ i : Fin (2*M), Reads v (Y i.val) (BitCircuit.code (idleLetter e q x i)))
    (hr : Runs n (recoverCount M p d) (recoverRows n z M p d m R A X Y) v)
    (i : Fin (2*M)) : Reads v (recovered n M p d i.val) (BitCircuit.code (x (e i))) := by
  obtain ⟨h₁,h⟩ := concat_run hr
  obtain ⟨h₂,h₃⟩ := concat_run h
  obtain ⟨hf',hg'⟩ := width_bounds hd m
  obtain ⟨ha₁,hb₁⟩ := cut_run hm hl hs hx hq hu s hf'.1 hf'.2 hz ha hf hX h₁ i
  obtain ⟨ha₂,hb₂⟩ := cut_run hm hl hs hx hq hu s hg'.1 hg'.2 hz ha hg hX h₂ i
  refine blend_read h₃ i ?_ ?_ ?_
  · intro he
    rwa [if_pos (ha₁.mp he)] at hb₁
  · intro he
    rwa [if_pos (ha₂.mp he)] at hb₂
  · intro hf'' hg''
    have he : (q i).1 = QueryKey.idle d i := by
      by_contra h'
      exact (active_size hd hm' hl hs hx hq i h').elim
        (fun ht => hf'' (ha₁.mpr ht)) (fun ht => hg'' (ha₂.mpr ht))
    have hy := hY i
    rw [idleLetter,if_pos he] at hy
    have hval := (reads_word (fin_numbered _)).mp hy
    refine (reads_word (fin_numbered _)).mpr ?_
    exact fun j hj => hval j (hj.trans_le (Nat.clog_mono_right 2 (Nat.le_succ d)))

section
variable {n z M p d m : ℕ → ℕ} {R : ℕ → ℕ → ℕ} {A X Y : ℕ → DataBank}
theorem recoverCount_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => recoverCount (M q) (p q) (d q)) :=
  nplus (backCount_fast hm hp hd) (nplus (backCount_fast hm hp hd)
    (blendCount_fast (nprod (fast_const 2) hm) (clog_fast.comp hd)))
theorem recovered_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    BinaryBank (fun q => recovered (n q) (M q) (p q) (d q)) :=
  blendWord_fast (nplus (nplus hn (backCount_fast hm hp hd)) (backCount_fast hm hp hd))
    (clog_fast.comp hd)
theorem recoverRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hp : Fast p) (hd : Fast d)
    (he : Fast m) (hr : TableBits R) (ha : BinaryBank A) (hx : BinaryBank X) (hy : BinaryBank Y) :
    TableRows (fun q => recoverRows (n q) (z q) (M q) (p q) (d q) (m q) (R q) (A q) (X q) (Y q)) := by
  have ht := backCount_fast hm hp hd
  have hu := nplus hn ht
  have hf := lowerSize_fast hd he
  have hg := upperSize_fast hd he
  intro i hi
  exact concat_fast ht (cutRows_fast hn hz (fast_const 0) hm hp hd hf hr ha hx)
    (fun {_} hj => concat_fast ht (cutRows_fast hu hz (secondAt_fast hp hm hf hg) hm hp hd hg hr ha hx)
      (blendRows_fast (nplus hu ht) (clog_fast.comp hd)
        (backFlag_fast hn hm hp hd) (backFlag_fast hu hm hp hd)
        (backWord_fast hn hm hp hd) (backWord_fast hu hm hp hd) hy) hj) hi
end

end FourierSchur.OrderingInverse

end
end

-- Main Swap Turn Base
section

/-! Transfer into every signed turn slab, and gather the same
physical words by scanning all buckets on the reverse pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPort
open Model SmallUniform
open InteractionLayerAddress (readKeys staticMask cutoff chooseKeys blankArm keys_agree)
open InteractionLayerShare (Positive ordering)
open InteractionLayerWindow (markWidth)
open InteractionLayerNext.Slot (two span orderedTable rows₀ payload perAlphabet used)
open PrefixCoordinates (Sites)
open BitCircuit (code)
open InteractionLayerRoute (fullBits)
open RegisterLoading.Rack (Seen Peek links links_read open_links)
open RegisterLoading.Bus (keep clock prefixBits seqAt enable minus)
open scoped Classical
variable {M g e j p n a d : ℕ} {c b : Bool} {v : ℕ → Bool}
  {k : Fin (M+1)} {τ : ℝ} {arm : Bits (2*M)}
open RegisterLoading.Bus (size letters)
open RegisterLoading.Rack (roundOut roundRows timeline)
open InteractionLayerNext.Slot (footprint)
open OrderingInverse (backCount backWord)

def offset (M p d : ℕ) := footprint p (orderedTable M (two d d))

def space (M p d : ℕ) := InteractionLayerNext.Slot.span p (keep p M) (orderedTable M (two d d))

theorem space_eq (M p d : ℕ) : space M p d = offset M p d + keep p M := by
  rw [space,InteractionLayerNext.Slot.span_sum]
  rfl

theorem offset_eq (M p d : ℕ) : offset M p d = used p M d := by
  simp only [offset,InteractionLayerNext.Slot.two_eq,if_true,InteractionLayerNext.Slot.orderedTable,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,InteractionLayerNext.Slot.footprint_perAlphabet]

def fwd (M p d g e j : ℕ) (side : Bool) :=
  let n := size p M d
  concatAt (cost M g) (rows n 0 M g e j side)
    (roundRows (n+cost M g) n M p d (bank n M g) (minus 0 p M) (Bus.letters p M d))

def exits (M p d g : ℕ) :=
  let n := size p M d
  let T := roundOut (n+cost M g) n M p d
  links p M d d T T id

theorem always (M g n : ℕ) : n+2 ≤ n+cost M g := by unfold cost; omega

def encode (hM : 0 < M) (p d g e j : ℕ) (side : Bool) :
    WireRule (size p M d) (space M p d) (cost M g + timeline M p d) := by
  let n := size p M d
  have h : 0+keep p M ≤ n := by simpa only [zero_add] using Bus.front_safe p M d
  have hf := prepare h g e j side
  have ht := (Bus.prefix_safe (h.trans (Nat.le_add_right n (cost M g)))).2.2.2
  have hy := raiseBank (Bus.letters_safe p M d) (Nat.le_add_right n (cost M g))
  have hz := always M g n
  have hr := Rack.round_before hz hf.2 ht hy hM
  refine ⟨fwd M p d g e j side,exits M p d g,
    concat_safe hf.1 (Rack.round_safe hz hf.2 ht hy),?_⟩
  rw [← Nat.add_assoc]
  exact Rack.links_before hr hr (fun i hi => show i < _ by omega)

def bwd (M p d g e j : ℕ) (side : Bool) :=
  let n := space M p d
  concatAt (cost M g) (rows n (offset M p d) M g e j side)
    (OrderingInverse.turnRows (n+cost M g) n 0 M p d id (bank n M g))

def returns (M p d g : ℕ) :=
  joinAt (keep p M) (seqAt (offset M p d)) (interleave (Nat.clog 2 d)
    (backWord (space M p d+cost M g) M p d))

def recover (hM : 0 < M) (p d g e j : ℕ) (side : Bool) :
    WireRule (space M p d) (size p M d) (cost M g + backCount M p d) := by
  let n := space M p d
  have h : offset M p d + keep p M ≤ n := (space_eq M p d).symm.le
  have hf := prepare h g e j side
  have hz := always M g n
  have hr : Accepts (n+cost M g) (used p M d) (fun i => id (0+i)) := by
    intro i hi
    rw [← offset_eq] at hi
    simp only [id,zero_add]
    omega
  refine ⟨bwd M p d g e j side,returns M p d g,
    concat_safe hf.1 (OrderingInverse.turn_safe hM hz hf.2 hr),?_⟩
  rw [← Nat.add_assoc]
  exact join_safe (Bus.seqAt_safe (h.trans ((Nat.le_add_right n _).trans (Nat.le_add_right _ _))))
    (interleave_safe (OrderingInverse.back_before _ _ _ _).2)

def target (p g e j : ℕ) (side b : Bool) (τ : ℝ) (k : Fin (M+1))
    (arm : Bits (2*M)) (hd : 1 ≤ d) (x : Sites M → Fin d) : Bits (space M p d) :=
  let u := fullBits p (fun _ => -τ) (keys M g e j side b k) (ordering M)
    ⟨0,hd⟩ (fun _ => false) x
  rows₀ p (payload u) (prefixBits p M k b τ arm) (orderedTable M (two d d))

end FourierSchur.RegisterLoading.TurnPort

end
end

-- Register Loading Front
section

/-! The full forward cut tape. It reads only the two quantized times,
the lane panel, the compact word and the retained prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Front
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (len)
open InteractionLayerRoute (Keys panel times)
open InteractionLayerEvolve (fiber cutBits cutWidth cutTag)
open QueryKey (Layer Static)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open CircuitPrinter.Channel (shiftBank)
open Site (passFee passRows keysBank flags keepBank signs markEnd shiftEnd)
open Rack (pairRows pairOut pairFee)
variable {S : Type} [Fintype S] [DecidableEq S] {n M d m p t : ℕ}
    {P W : DataBank} {X Y Z : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def fee (M p d m : ℕ) := passFee (2*M) d m + pairFee M p d
def rows (n M p d m : ℕ) (P W : DataBank) (X Y : ℕ → ℕ) :=
  concatAt (passFee (2*M) d m) (passRows n (2*M) d m P W)
    (pairRows (n+passFee (2*M) d m) n M p d (lowerSize d m) (upperSize d m)
      (keysBank n (2*M) d m P) (flags n (2*M) d m P)
      (shiftBank (markEnd n (2*M) d m) d) (signs (2*M) P) X Y)

def out (n M p d m t : ℕ) (P : DataBank) (Z : ℕ → ℕ) :=
  pairOut (n+passFee (2*M) d m) M p d (lowerSize d m) (upperSize d m)
    (echo t M d Z (keysBank n (2*M) d m P) (keepBank (shiftEnd n (2*M) d m) d))

theorem lo (hd : 0 < d) (m : ℕ) : 0 < lowerSize d m ∧ lowerSize d m ≤ d :=
  ⟨lt_of_lt_of_le (Nat.zero_lt_one) (le_max_left _ _),max_le hd (Nat.div_le_self _ _)⟩

theorem hi (hd : 0 < d) (m : ℕ) : 0 < upperSize d m ∧ upperSize d m ≤ d := by
  unfold upperSize
  have := Nat.div_le_self (d-1) (2^(min m (Nat.clog 2 d)))
  exact ⟨Nat.succ_pos _,(Nat.succ_le_succ this).trans (le_of_eq (Nat.sub_add_cancel hd))⟩

theorem ready (hm : 0 < M) (hd : 0 < d) (m : ℕ)
    (hp : Available n (2*M) (Site.head (2*M)+3) P)
    (hw : Available n (2*M) (Nat.clog 2 d) W)
    (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y) (hz : Accepts n t Z) :
    Live n (fee M p d m) (rows n M p d m P W X Y) ∧
    Accepts (n+fee M p d m)
      (Slot.span p (cutWidth t M d) (orderedTable M (two (lowerSize d m) (upperSize d m))))
      (out n M p d m t P Z) := by
  obtain ⟨hl,hu,hq,ha,hs,hk⟩ := Site.pass_ready hp hw m
  have he := Nat.le_add_right n (passFee (2*M) d m)
  rw [fee,← Nat.add_assoc]
  exact ⟨concat_safe hl (Rack.pair_safe hu hq ha hs ((Site.signs_safe hp).weaken he)
      (hx.weaken he) (hy.weaken he) (lo hd m).2 (hi hd m).2),
    Rack.pair_before p hm (lo hd m).2 (hi hd m).2 (echo_before (hz.weaken he) hq hk)⟩

theorem run (hl : Level m rs) (hs : Static rs) (hf : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M) (hd : 0 < d)
    (s : Bool → ℝ)
    (hp : ∀ i : Fin (2*M), Reads v (P i.val) (code (panel e o rs i)))
    (hw : ∀ i : Fin (2*M), Reads v (W i.val) (code (x (e i))))
    (hx : Reads v X (code (times p s).1)) (hy : Reads v Y (code (times p s).2))
    {tag : Model.Bits t} (hv : Reads v Z tag)
    (h : Runs n (fee M p d m) (rows n M p d m P W X Y) v) :
    Reads v (out n M p d m t P Z)
      (rows₀ p (payload (cutBits p s e o rs m z x)) (retag t M d (cutTag e z x tag))
        (orderedTable M (two (lowerSize d m) (upperSize d m)))) := by
  obtain ⟨hlive,hpair⟩ := concat_run h
  obtain ⟨hfix,hq,ha,hu,hk⟩ := Site.pass_run (o:=o) hl hs hf hp hw hlive
  have hsign := Site.signs_run (a:=panel e o rs) hp
  exact Rack.pair_run hl hs hf hz hr hm (lo hd m) (hi hd m) s hfix hq ha hu hsign hx hy
    (echo_read (e:=e) (x:=x) (q:=z) hv hq hk) hpair

end FourierSchur.RegisterLoading.Front

end
end

-- Ordering Inverse Cost
section

/-! Charge the entire inverse sweep to the same base price as one
positive sweep. This includes the flag reduction and both idle selectors. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
namespace FourierSchur.OrderingInverse
open SmallUniform InteractionLayerNext RegisterLoading.Rack

theorem blend_reserve (M p d : ℕ) :
    blendCount (2*M) (Nat.clog 2 d) ≤ reserve M p d := by
  have h : blendCount (2*M) (Nat.clog 2 d) =
      M * (16*Nat.clog 2 d) := by unfold blendCount; ring
  rw [h]
  exact (Nat.mul_le_mul_left M
    (by omega : 16*Nat.clog 2 d ≤ 4*(17+6*p)+16*(1+Nat.clog 2 d))).trans (Nat.le_add_left _ _)

theorem sweep_reserve (M p d : ℕ) :
    sweepCount M (Nat.clog 2 d) ≤ reserve M p d * entryCount M := by
  let w := Nat.clog 2 d
  have he : 0 < entryCount M := by unfold entryCount bandCount; omega
  have hu : mergeCount (entryCount M) w ≤ (3+4*(1+w))*entryCount M := by
    rw [mergeCount,scanCost,Nat.add_mul]
    omega
  have hb : M*(2*(3+4*(1+w))) ≤ reserve M p d :=
    (Nat.mul_le_mul_left M
      (by unfold w; omega : 2*(3+4*(1+w)) ≤ 4*(17+6*p)+16*(1+Nat.clog 2 d))).trans
      (Nat.le_add_left _ _)
  calc
    _ ≤ (3+4*(1+w))*entryCount M * (2*M) := Nat.mul_le_mul_right _ hu
    _ = M*(2*(3+4*(1+w))) * entryCount M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb

theorem back_rate (M p d : ℕ) : backCount M p d ≤ 4*timeline M p d := by
  have hh := sweep_reserve M p d
  rw [backCount,timeline,entryCount,Nat.mul_left_comm (reserve M p d) 2]
  rw [entryCount,Nat.mul_left_comm (reserve M p d) 2] at hh
  omega

theorem recover_rate (M p d : ℕ) : recoverCount M p d ≤ 9*timeline M p d := by
  have hb := back_rate M p d
  have hh : blendCount (2*M) (Nat.clog 2 d) ≤ timeline M p d := by
    apply (blend_reserve M p d).trans
    rw [timeline,bandCount,Nat.mul_succ]
    omega
  unfold recoverCount
  omega

end FourierSchur.OrderingInverse

end
end

-- Main Swap Turn Live
section

/-! Exact positive-length action and verification of the zero branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7300
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPort
open Model SmallUniform
open InteractionLayerAddress (readKeys staticMask cutoff chooseKeys blankArm keys_agree)
open InteractionLayerShare (Positive ordering)
open InteractionLayerWindow (markWidth)
open InteractionLayerNext.Slot (two span orderedTable rows₀ payload perAlphabet used)
open PrefixCoordinates (Sites)
open BitCircuit (code)
open InteractionLayerRoute (fullBits)
open RegisterLoading.Rack (Seen Peek links links_read open_links)
open RegisterLoading.Bus (keep clock prefixBits seqAt enable minus)
open scoped Classical
variable {M g e j p n a d : ℕ} {c b : Bool} {v : ℕ → Bool}
  {k : Fin (M+1)} {τ : ℝ} {arm : Bits (2*M)}
open RegisterLoading.Bus (size letters)
open RegisterLoading.Rack (roundOut roundRows timeline)
open InteractionLayerNext.Slot (footprint)
open OrderingInverse (backCount backWord)

theorem forward (hM : 0 < M) (hd : 1 ≤ d) (g e j : ℕ) (c b : Bool)
    (k : Fin (M+1)) (τ : ℝ) (arm : Bits (2*M)) (x : Sites M → Fin d) :
    (encode hM p d g e j c).Maps (RegisterBus.bits (clock p M k b τ) arm (x ∘ ordering M))
      (target p g e j c b τ k arm hd x) := by
  intro v hx hv
  let s := size p M d
  change Runs s (cost M g + timeline M p d) (fwd M p d g e j c) v at hv
  obtain ⟨h₁,h₂⟩ := concat_run hv
  have hp : AtBits v 0 (prefixBits p M k b τ arm) := (at_join.mp hx).1
  obtain ⟨hz,h⟩ := decode hp h₁
  obtain ⟨_,_,ht,_⟩ := Bus.prefix_read hp
  obtain ⟨hr,hy⟩ := Bus.read_input hx
  have hh := Rack.round_run (keys M g e j c b k) hM hd (lengths _ _ _ _ _ _ _)
    (-τ) (ordering M) x hz h ht hy h₂
  exact links_read hh hh hr

theorem backward (hM : 0 < M) (hd : 1 ≤ d) (g e j : ℕ) (c b : Bool)
    (k : Fin (M+1)) (τ : ℝ) (arm : Bits (2*M)) (x : Sites M → Fin d) :
    (recover hM p d g e j c).Maps (target p g e j c b τ k arm hd x)
      (RegisterBus.bits (clock p M k b τ) arm (x ∘ ordering M)) := by
  intro v hx hv
  let s := space M p d
  change Runs s (cost M g + backCount M p d) (bwd M p d g e j c) v at hv
  obtain ⟨h₁,h₂⟩ := concat_run hv
  have ht : Peek v id 0 (target p g e j c b τ k arm hd x) := hx
  unfold target at ht
  obtain ⟨ha,_,hz⟩ := open_links ht
  have hp : AtBits v (offset M p d) (prefixBits p M k b τ arm) := hz
  obtain ⟨hf,h⟩ := decode hp h₁
  have hu := OrderingInverse.turn_run hM (lengths M g e j c b k) (fun _ => -τ)
    (ordering M) ⟨0,hd⟩ (fun _ => false) x hf h ha h₂
  exact Reads.joined (show Reads v (seqAt (offset M p d)) (prefixBits p M k b τ arm) from hz)
    (hot_read (x:=fun i => code (x (ordering M i))) (fun i => (hu i).2))

open InteractionLayerGeneral (arms headerAt turnOutput)

def gates (hM : 0 < M) (p d g e j : ℕ) (side : Bool) :=
  Guard.build M (encode hM p d g e j side) (recover hM p d g e j side)

theorem basis (hM : 0 < M) (hd : 1 ≤ d) (H g e j : ℕ) (c : Bool) (en : ℕ → Bool) (τ : ℝ) :
    RegisterBus.basisPort (arms M 0 (fun _ => false)) (headerAt H en τ)
      (turnOutput H g e j c en τ hd) (gates hM (InteractionLayerNext.Slot.bits H) d g e j c).2 := by
  let p := InteractionLayerNext.Slot.bits H
  let u k := if en k then τ else 0
  let f := arms M 0 (fun _ => false)
  have he (k : Positive M) (x : Sites M → Fin d) :
      turnOutput H g e j c en τ hd k x =
        target p g e j c (en k.val.val) (u k.val.val) k.val (f k) hd x := by
    have hh : (if en k.val.val then -τ else 0) = -u k.val.val := by
      cases hk : en k.val.val <;> simp [u,hk]
    unfold turnOutput
    rw [hh]
    rfl
  refine Guard.port (r:=encode hM p d g e j c) (s:=recover hM p d g e j c) ?_ ?_
  · intro k x
    rw [he]
    exact forward hM hd g e j c (en k.val.val) _ _ _ x
  · intro k x
    rw [he]
    exact backward hM hd g e j c (en k.val.val) _ _ _ x

end FourierSchur.RegisterLoading.TurnPort

end
end
