import FourierSchur.Recursion.CutWords
import FourierSchur.Recursion.BothPieces
import FourierSchur.Recursion.Silent

-- Recursive Compiler Cut Price
section

/-! One extra precision bit in the shared exponent pays for both alternating calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform
open RectRegisters (W Item)
open InteractionLayerNext (PortAction Printed)
open RowRecursionPrice (tolerance)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits bits_fast)
variable {n d v N L : ℕ} {A : ℝ} {f g u l : ℕ → ℕ}

theorem middle_error (h : (A+1)*L≤N) :
    Complement.error (denominator (N+1)) ≤ tolerance A L/8 := by
  have t := denom_pos N
  have a : denominator (N+1) = denominator N * 4 := by
    unfold denominator
    rw [show 2*(N+1)+3=2*N+3+2 by omega,pow_add]
    rfl
  rw [Complement.error,a,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (enough h)
  rw [← add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [(show (0:ℝ) ≤ denominator N by positivity)]

def pieces (hn : 2≤n) (d v N : ℕ) :=
  fill (n:=n) (by omega) d v (CutWords.middle hn d v (denominator (N+1)))

def rectangle (hn : 2≤n) (hd : 2≤d) (v N : ℕ) := program hn hd N (pieces hn d v N)

theorem rectangle_run (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N) :
    Enc (rectangle hn hd v N) (d*v) d v (by omega) (tolerance A L) := by
  apply encode hn hd hv h (CutWords.middle hn d v (denominator (N+1)))
  have hs := Nat.le_mul_of_pos_right d hv
  have ht := Nat.le_mul_of_pos_left v (show 0<d by omega)
  obtain ⟨i,j,t⟩ := CutWords.middle_run hn (Nat.mul_comm d v) hd hs ht (denom_pos (N+1))
  refine ⟨i,j,?_⟩
  intro I inst r a
  exact ⟨(t I r a).1,(t I r a).2.trans (mul_le_mul_of_nonneg_right (middle_error h)
    (norm_nonneg _))⟩

theorem rectangle_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Small l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Printed (fun q => rectangle (hn q) (hd q) (u q) (l q)) :=
  machine hf hg hu hl hn hd
    (CutWords.middle_print hf hg hu (denom_fast (hl.add (Small.const 1))) hn)

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Close
section

/-! Explicit bill for the printed rectangle. Three copies of the same Fourier list are charged separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform
open RectRegisters (W Item)
open InteractionLayerNext (PortAction Printed)
open RowRecursionPrice (tolerance)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits bits_fast)
variable {n d v N L : ℕ} {A : ℝ} {f g u l : ℕ → ℕ}

def coefficient := 4*(163000000*(4*6^4) + 25000*8) + 256000*8 + 3*163000000*(4*6^4)

theorem scale_bounded (h : (n:ℝ) ≤ Real.exp N) :
    Grid.scale n ≤ 8*n*(N+1)^5 := by
  have a := (clock_size h (d:=n) le_rfl).1
  change n*(bits n+1)^3 ≤ _
  calc
    _ ≤ n*(2*(N+1))^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 8*n*(N+1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem part_cost (hn : 2≤n) (h : (n:ℝ) ≤ Real.exp N) (hd : d≤n) (hv : v≤n) :
    fixed (pieces hn d v N) ≤ (4*(163000000*(4*6^4)+25000*8)+256000*8)*n*(N+2)^5 := by
  have h' : (n:ℝ) ≤ Real.exp (N+1:ℕ) :=
    h.trans (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ N))
  have a := scale h' hv
  have b := scale_bounded h'
  have c := CutWords.middle_cost hn hd hv (denominator (N+1))
  have t := other_cost hn hd v (CutWords.middle hn d v (denominator (N+1)))
  apply le_trans t
  have p : Alternating.price n (v+n) (denominator (N+1)) =
      163000000*cosetFrontScale n (v+n) (denominator (N+1)) + 25000*Grid.scale n := by
    change _ + 25000*n*(bits n+1)^3 = _ + 25000*(n*(bits n+1)^3)
    rw [Nat.mul_assoc]
  rw [p] at c
  change _ ≤ _ * n * (N+1+1)^5
  rw [Nat.mul_assoc] at a b ⊢
  omega

theorem rectangle_bill (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N)
    (hs : d≤n) (hv : v≤n) :
    (rectangle hn hd v N).2.length ≤
      coefficient*n*(N+2)^5 + 3*(Binary.callAt N n).2.length := by
  apply (total hn hd h hs (pieces hn d v N)).trans
  have t := part_cost hn h hs hv
  have e := Nat.mul_le_mul_left (4*6^4*n)
    (Nat.pow_le_pow_left (Nat.le_succ (N+1)) 5)
  change 4*6^4*n*(N+1)^5 ≤ 4*6^4*n*(N+1+1)^5 at e
  unfold coefficient
  rw [Nat.add_mul,Nat.add_mul]
  have a : 3*163000000*(4*6^4)*n*(N+2)^5 = 3*163000000*(4*6^4*n*(N+1+1)^5) := by ring
  rw [a]
  omega

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Gate
section

/-! Select the rectangular call on the same packed request as the four deformation devices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform
open RectRegisters (W Item)
open InteractionLayerNext (PortAction Printed)
open RowRecursionPrice (tolerance)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM
open RowRecursionPrint (bits bits_fast)
variable {n d v N L : ℕ} {A : ℝ} {f g u l : ℕ → ℕ}

open RowExtension.Integrated (fields fields_fast)
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (width delta)
variable {M s w r : ℕ}

def height (z : ℕ) := max 2 (fields z).2.2
def capacity (z : ℕ) := max 2 ((fields z).2.2 * requested z)
theorem height_pos (z : ℕ) : 2≤height z := le_max_left _ _
theorem capacity_pos (z : ℕ) : 2≤capacity z := le_max_left _ _
def dispatch (z : ℕ) : Box :=
  rectangle (capacity_pos z) (height_pos z) (requested z) z.unpair.1.unpair.1

theorem dispatch_print {z : ℕ → ℕ} (hz : Fast z)
    (hb : Small (fun q => (z q).unpair.1.unpair.1)) :
    Printed (fun q => dispatch (z q)) :=
  rectangle_print (max_fast (fast_const 2) (nprod (fields_fast.snd.snd.comp hz)
    (Binary.requested_fast.comp hz))) (max_fast (fast_const 2) (fields_fast.snd.snd.comp hz))
    (Binary.requested_fast.comp hz) hb (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem on_pack (hd : 2≤2*delta L r) (hv : 1≤width M r w) (s N : ℕ) :
    dispatch (pack N L M r s w) =
      rectangle (hd.trans (Nat.le_mul_of_pos_right _ hv)) hd (width M r w) N := by
  have e {n d v : ℕ} (hn : 2≤n) (hd : 2≤d) {a b c p : ℕ} (ha : 2≤a) (hb : 2≤b)
      (h₁ : n=a) (h₂ : d=b) (h₃ : v=c) (h₄ : N=p) :
      rectangle hn hd v N = rectangle ha hb c p := by subst a b c p; rfl
  symm
  unfold dispatch
  apply e
  · simp only [capacity,fields,pack,requested,Nat.unpair_pair]
    exact (max_eq_right (hd.trans (Nat.le_mul_of_pos_right _ hv))).symm
  · simp only [height,fields,pack,Nat.unpair_pair]
    exact (max_eq_right hd).symm
  · simp only [requested,pack,fields,Nat.unpair_pair]
  · simp only [pack,Nat.unpair_pair]

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Ledger
section

/-! The packed call has the right retained width, total Fourier capacity and non-Fourier fee. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform
open RectRegisters (W Item)
open InteractionLayerNext (PortAction Printed)
open RowRecursionPrice (tolerance)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM
open RowRecursionPrint (bits bits_fast)
variable {n d v N L : ℕ} {A : ℝ} {f g u l : ℕ → ℕ}

open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input width delta)
variable {M s w r K : ℕ} {B : ℝ}

theorem packed_bill (x : Input L M r s w) (ha : (A+1)*L ≤ N) (hm : (M:ℝ) ≤ Real.exp N) :
    let d := 2*delta L r
    let v := width M r w
    let z := pack N L M r s w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    Enc (dispatch z) (d*v) d v (by omega) (tolerance A L) ∧
      L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧
      (dispatch z).2.length ≤ coefficient*M*(N+2)^5+3*(Binary.actual z).2.length := by
  intro d v z hd
  have hv : 1≤v := (RowRecursionPrice.width_ok x).1
  have h : d*v≤M := (RowRecursionPrice.boundary_ok x).2.2
  have b : L^5*(d*v) ≤ 12*M := (RowRecursionPrice.boundary_ok x).2.1
  have hs := Nat.le_mul_of_pos_right d hv
  have ht := Nat.le_mul_of_pos_left v (by omega : 0<d)
  unfold z
  rw [on_pack hd hv,Binary.decode]
  refine ⟨rectangle_run (hd.trans hs) hd hv ha,?_,(RowRecursionPrice.width_ok x).2.1,h,?_⟩
  · rw [Nat.mul_left_comm];omega
  · exact (rectangle_bill (hd.trans hs) hd ((Nat.cast_le.mpr h).trans hm) hs ht).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _)

theorem shared_bill (x : Input L M r s w) (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (B*L)) (K : ℕ) (A : ℝ) :
    let N := MainPhysical.multiplier K A B * L
    let d := 2*delta L r
    let v := width M r w
    let z := pack N L M r s w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    Enc (dispatch z) (d*v) d v (by omega) (tolerance A L) ∧
      L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧
      (dispatch z).2.length ≤ coefficient*M*(N+2)^5+3*(Binary.actual z).2.length :=
  packed_bill x (MainPhysical.clocks x hb K A).2.1 (MainPhysical.clocks x hb K A).2.2.1

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Limit
section

/-! The insertion sequence has one printer on every fast row address with a polynomial precision clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform QueryPhysical
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (PortAction Printed Installed chain chain_printed)
open InteractionLayerNext.Rows (pack)
open RowExtension.Integrated (fields fields_fast)
open RowRecursionPrice (Input width delta tolerance)
open MainPhysical (interpret multiplier)
open RowExtension (Book)
open TransformReduction (Machine)
open Direct (Enc)
open Direct.Explicit.Lane (dispatch dispatch_print shared_bill coefficient)
open RowCut (Words)
variable {V T E F : Machine} {M L u s w K N e t : ℕ} {A B : ℝ}

theorem rework {z : ℕ → ℕ} (hz : Fast z) (he : Printed (fun q => E (z q)))
    (hf : Printed (fun q => F (z q))) : Printed (fun q => work E F (z q)) := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have i := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have h := EffectiveLibraryBinary.nat_sub.comp (sw.fst.pair i)
  exact choose_print (fields_fast.fst.comp hz) (fields_fast.snd.fst.comp hz)
    (fields_fast.snd.snd.comp hz) (h.comp hz) (Direct.Explicit.Binary.requested_fast.comp hz)
    he hf

def wired (T E : Machine) (z : ℕ) := program T E dispatch z

theorem wired_print {z : ℕ → ℕ} (hz : Fast z) (hn : Small (fun q => (z q).unpair.1.unpair.1))
    (ht : Printed T) (he : Printed (fun q => E (z q))) :
    Printed (fun q => wired T E (z q)) :=
  chain_printed ((binaryPass_printed ht).reindex hz)
    (chain_printed (rework (E:=E) (F:=dispatch) hz he (dispatch_print hz hn))
      ((Tail.printed ht).reindex hz))

def timestamp (q : ℕ) : ℕ :=
  Nat.pair (Nat.pair (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.1.unpair.2) q.unpair.2

theorem timestamp_small : Small (fun q => (timestamp q).unpair.1.unpair.1) := by
  simp only [timestamp,Nat.unpair_pair]
  exact RowHalvingPrint.small_clog.comp (TMPair.unpair.comp TMPair.unpair.fst).fst

set_option maxHeartbeats 150000 in
theorem timestamp_fast : Fast timestamp := by
  have a := TMPair.unpair.comp TMPair.unpair.fst
  exact OriginalAlphabet.Hot.Actual.pair_nat
    (OriginalAlphabet.Hot.Actual.pair_nat (RowHalvingPrint.small_clog.binary.comp a.fst) a.snd)
    TMPair.unpair.snd

theorem timestamp_at (N L M u s w : ℕ) :
    timestamp (pack (2^N) L M u s w) = pack N L M u s w := by
  simp only [timestamp,pack,Nat.unpair_pair,Nat.clog_pow _ _ (by decide : 1<2)]

theorem printed_wired (ht : Printed T) (he : Printed E) :
    Printed (fun q => wired T E (timestamp q)) :=
  wired_print timestamp_fast timestamp_small ht (he.reindex timestamp_fast)

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Cut Ready
section

/-! Actual rectangle and insertion at one address, before installing strict control. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform QueryPhysical
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (PortAction Printed Installed chain chain_printed)
open InteractionLayerNext.Rows (pack)
open RowExtension.Integrated (fields fields_fast)
open RowRecursionPrice (Input width delta tolerance)
open MainPhysical (interpret multiplier)
open RowExtension (Book)
open TransformReduction (Machine)
open Direct (Enc)
open Direct.Explicit.Lane (dispatch dispatch_print shared_bill coefficient)
open RowCut (Words)
variable {V T E F : Machine} {M L u s w K N e t : ℕ} {A B : ℝ}

theorem wired_family :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧ MainPhysical.four_calls V T t K e ∧
      (∀ E : Machine, Printed E → Printed (fun q => wired T E (timestamp q))) ∧
      ∀ (A B : ℝ), 0 < A → ∀ {L M u s w : ℕ}, ∀ x : Input L M u s w,
      ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
      let N := multiplier K A B * L
      let z := pack N L M u s w
      let d := 2*delta L u
      let c := d+(s-u)
      let v := width M u w
      let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
      let hc : 2≤c := (by unfold c; omega)
      let ε := tolerance A L
      let b := M*N^e
      let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
      ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
        let rate := (M/(s+w)+1)^3*R
        Installed V lib N M (s+w) G rate δ ∧
        (∃ bills, Book V (interpret T) lib N L M u s w b rate H ε bills) ∧
        L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧
        (dispatch z).2.length ≤ Direct.Explicit.Lane.coefficient*M*(N+2)^5+3*(Direct.Explicit.Binary.actual z).2.length ∧
        ∀ E : Machine,
          Enc (E z) (RowRecursionChild.cap M c v) c v (by omega) ε →
          let p := wired T E (timestamp (pack (2^N) L M u s w))
          amount p ≤ amount (E z) + amount (dispatch z) +
            3*AppendRoute.fee M + 4*b*(1+rate) + 24*b ∧
          amount (undo p) = amount p ∧
          ∀ ψ : Words (RecursiveCompiler.Labels L M u s w),
            let err := Real.exp (-A*L)*‖ψ‖
            Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) err ∧
            Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err := by
  obtain ⟨V,T,t,K,e,hv,ht,hp,hf,a⟩ := supplied
  refine ⟨V,T,t,K,e,hv,ht,hp,hf,fun E he => printed_wired ht he,?_⟩
  intro A B ha L M u s w x hb h₇ hL N z d c v hd hc ε b H
  obtain ⟨lib,G,R,δ,hg,hr,hi,book,f⟩ := a A B ha x hb h₇ hL
  obtain ⟨hF,b₁,b₂,b₃,b₄⟩ := shared_bill x hb K A
  refine ⟨lib,G,R,δ,hg,hr,hi,book,b₁,b₂,b₃,b₄,?_⟩
  intro E hE
  rw [timestamp_at]
  exact (f E dispatch hE hF).2

end FourierSchur.RecursiveCompiler.Insertion

end
end
