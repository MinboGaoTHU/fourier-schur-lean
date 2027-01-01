import Reference.Recursion.CutWords
import Reference.Recursion.BothPieces
import Reference.Recursion.Silent

-- Recursive Compiler Cut Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Complement.error (denominator (N+1)) ≤ tolerance A L/8 := by sorry

def pieces (hn : 2≤n) (d v N : ℕ) :=
  fill (n:=n) (by omega) d v (CutWords.middle hn d v (denominator (N+1)))

def rectangle (hn : 2≤n) (hd : 2≤d) (v N : ℕ) := program hn hd N (pieces hn d v N)

theorem rectangle_run (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N) :
    Enc (rectangle hn hd v N) (d*v) d v (by omega) (tolerance A L) := by sorry

theorem rectangle_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Small l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Printed (fun q => rectangle (hn q) (hd q) (u q) (l q)) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Close
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Grid.scale n ≤ 8*n*(N+1)^5 := by sorry

theorem part_cost (hn : 2≤n) (h : (n:ℝ) ≤ Real.exp N) (hd : d≤n) (hv : v≤n) :
    fixed (pieces hn d v N) ≤ (4*(163000000*(4*6^4)+25000*8)+256000*8)*n*(N+2)^5 := by sorry

theorem rectangle_bill (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N)
    (hs : d≤n) (hv : v≤n) :
    (rectangle hn hd v N).2.length ≤
      coefficient*n*(N+2)^5 + 3*(Binary.callAt N n).2.length := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem height_pos (z : ℕ) : 2≤height z := by sorry

theorem capacity_pos (z : ℕ) : 2≤capacity z := by sorry

def dispatch (z : ℕ) : Box :=
  rectangle (capacity_pos z) (height_pos z) (requested z) z.unpair.1.unpair.1

theorem dispatch_print {z : ℕ → ℕ} (hz : Fast z)
    (hb : Small (fun q => (z q).unpair.1.unpair.1)) :
    Printed (fun q => dispatch (z q)) := by sorry

theorem on_pack (hd : 2≤2*delta L r) (hv : 1≤width M r w) (s N : ℕ) :
    dispatch (pack N L M r s w) =
      rectangle (hd.trans (Nat.le_mul_of_pos_right _ hv)) hd (width M r w) N := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (dispatch z).2.length ≤ coefficient*M*(N+2)^5+3*(Binary.actual z).2.length := by sorry

theorem shared_bill (x : Input L M r s w) (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (B*L)) (K : ℕ) (A : ℝ) :
    let N := MainPhysical.multiplier K A B * L
    let d := 2*delta L r
    let v := width M r w
    let z := pack N L M r s w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    Enc (dispatch z) (d*v) d v (by omega) (tolerance A L) ∧
      L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧
      (dispatch z).2.length ≤ coefficient*M*(N+2)^5+3*(Binary.actual z).2.length := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Cut Limit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hf : Printed (fun q => F (z q))) : Printed (fun q => work E F (z q)) := by sorry

def wired (T E : Machine) (z : ℕ) := program T E dispatch z

theorem wired_print {z : ℕ → ℕ} (hz : Fast z) (hn : Small (fun q => (z q).unpair.1.unpair.1))
    (ht : Printed T) (he : Printed (fun q => E (z q))) :
    Printed (fun q => wired T E (z q)) := by sorry

def timestamp (q : ℕ) : ℕ :=
  Nat.pair (Nat.pair (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.1.unpair.2) q.unpair.2

theorem timestamp_small : Small (fun q => (timestamp q).unpair.1.unpair.1) := by sorry

set_option maxHeartbeats 150000 in
theorem timestamp_fast : Fast timestamp := by sorry

theorem timestamp_at (N L M u s w : ℕ) :
    timestamp (pack (2^N) L M u s w) = pack N L M u s w := by sorry

theorem printed_wired (ht : Printed T) (he : Printed E) :
    Printed (fun q => wired T E (timestamp q)) := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Cut Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end
