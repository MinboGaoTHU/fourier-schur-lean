import FourierSchur.Recursion.GridProgram
import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.Recursion.MaskPrint

-- Recursive Compiler Read Rows
section

/-! Read and write all four tracks of a Fourier packet using only
consecutive binary addresses. Slots past the end of the path matter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open RectWire (pkt)
variable {a b c e : DataBank} {r : ℕ → ℕ}

def block (a b c e : DataBank) (j : ℕ) :=
  if j%4=0 then a (j/4) else if j%4=1 then b (j/4)
  else if j%4=2 then c (j/4) else e (j/4)

def taps (n : ℕ) (r : ℕ → ℕ) (a b c e : DataBank) :=
  interleave (bits n) (mixBanks 1 (fun _ => r) (block a b c e))

theorem taps_safe (hr : Accepts p (bits n) r)
    (ha : Available p n (bits n) a) (hb : Available p n (bits n) b)
    (hc : Available p n (bits n) c) (he : Available p n (bits n) e) :
    Accepts p (W n) (taps n r a b c e) := by
  apply interleave_safe (k:=n*4+1)
  intro j hj
  rw [mixBanks]
  split
  · exact hr
  · have h : (j-1)/4 < n := by omega
    unfold block
    split
    · exact ha _ h
    split
    · exact hb _ h
    split
    · exact hc _ h
    · exact he _ h

theorem taps_read (q : GateBounds.Pairs n) (hr : Encodes y (bits n) r q.1.val)
    (ha : ∀ j : Fin n, Encodes y (bits n) (a j.val) (field (pkt q) j 0).val)
    (hb : ∀ j : Fin n, Encodes y (bits n) (b j.val) (field (pkt q) j 1).val)
    (hc : ∀ j : Fin n, Encodes y (bits n) (c j.val) (field (pkt q) j 2).val)
    (he : ∀ j : Fin n, Encodes y (bits n) (e j.val) (field (pkt q) j 3).val) :
    Reads y (taps n r a b c e) ((FourierCode.code n).output q) := by
  apply records_read (h:=Nat.le_of_lt_succ q.1.isLt) (p:=FourierCode.coords q.2)
  intro j
  cases j using Fin.cases with
  | zero => exact hr
  | succ j =>
    obtain ⟨⟨i,z⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin _).surjective j
    have t : (finProdFinEquiv (i,z)).val = z.val+4*i.val := rfl
    have a₁ : (z.val+4*i.val)%4 = z.val := by omega
    have a₂ : (z.val+4*i.val)/4 = i.val := by omega
    simp only [mixBanks,Fin.val_succ,not_lt_of_ge (Nat.le_add_left 1 _),if_false,
      Nat.add_sub_cancel,t,block,a₁,a₂]
    fin_cases z
    · exact ha i
    · exact hb i
    · exact hc i
    · exact he i

def route (n z : ℕ) : DataBank := fun j => portField n j z
theorem route_safe (n : ℕ) (hz : k<4) : Available (W n) n (bits n) (route n k) :=
  fun _ hj => portField_safe hj hz le_rfl

theorem source (q : GateBounds.Pairs n) (hx : AtBits y 0 ((FourierCode.code n).output q))
    (j : Fin (n*4+1)) :
    Encodes y (bits n) (wordAt 0 (bits n) j.val) ((pkt q).data j).val := by
  intro l hl
  have e := (hx (finProdFinEquiv (j,⟨l,hl⟩))).trans
    (record_bit (Nat.le_of_lt_succ q.1.isLt) (FourierCode.coords q.2) j ⟨l,hl⟩)
  change y (0+(l+bits n*j.val)) = _ at e
  rw [Nat.add_comm l,← Nat.add_assoc] at e
  exact e

theorem track (q : GateBounds.Pairs n) (hx : AtBits y 0 ((FourierCode.code n).output q))
    (z : Fin 4) (j : Fin n) :
    Encodes y (bits n) (route n z.val j.val) (field (pkt q) j z).val :=
  source q hx (finProdFinEquiv (j,z)).succ

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Read Print
section

/-! The same four-track wiring applies to encoding, to the erasing
circuit, and to substituting the canonical tableau. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
variable {A B C D : ℕ → DataBank} {R : ℕ → ℕ → ℕ}

theorem block_fast (ha : BinaryBank A) (hb : BinaryBank B)
    (hc : BinaryBank C) (he : BinaryBank D) :
    BinaryBank (fun q => block (A q) (B q) (C q) (D q)) := by
  intro i hi j hj
  have t := TMDiv.nat_mod.comp (hi.pair (fast_const 4))
  have r := TMDiv.nat_div.comp (hi.pair (fast_const 4))
  simp only [block,ite_apply]
  exact fast_if_eq (z:=0) t (ha r hj) (fast_if_eq (z:=1) t (hb r hj)
    (fast_if_eq (z:=2) t (hc r hj) (he r hj)))

theorem taps_fast (hf : Fast f) (hr : TableBits R)
    (ha : BinaryBank A) (hb : BinaryBank B)
    (hc : BinaryBank C) (he : BinaryBank D) :
    TableBits (fun q => taps (f q) (R q) (A q) (B q) (C q) (D q)) := by
  have t : BinaryBank (fun q _ => R q) := fun {_} _ {_} hj => hr hj
  intro i hi
  exact interleave_fast (bits_fast hf)
    (mixBanks_fast (fast_const 1) t (block_fast ha hb hc he)) hi

theorem route_fast (hf : Fast f) (z : ℕ) : BinaryBank (fun q => route (f q) z) :=
  fun {_} hi {_} hj => portField_fast hf hi (fast_const z) hj

theorem header_fast (hf : Fast f) : TableBits (fun q => Grid.header (f q)) :=
  fun {_} hi => wordAt_fast (fast_const 0) (bits_fast hf) (fast_const 0) hi

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Highest Shape
section

/-! The standardization of the highest filling is exactly row-major
enumeration. In particular its two coordinate tracks can be printed
with division and remainder, without an oracle for a tableau. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
def positions (hd : height s≤d) (hv : width s≤v) :=
  loc hd hv ∘ (standardize (highest s hd)).val.symm

theorem first_letter (hd : height s≤d) (hv : width s≤v) (j : Fin k) :
    (positions hd hv j).1 = letters (highest s hd) j := by
  let G := highest s hd
  have e := standardize_refines G ((standardize G).val.symm j)
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem increasing (hd : height s≤d) (hv : width s≤v) :
    StrictMono (toLex ∘ positions hd hv) := by
  let T := standardize (highest s hd)
  have f : Monotone (fun j => (positions hd hv j).1) := by
    simp only [first_letter]
    exact Tuple.monotone_sort _
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (f hij.le).eq_or_lt with e|e
  · refine Or.inr ⟨e,?_⟩
    by_contra! a
    have b : T.val.symm j ≤ T.val.symm i := ⟨e.ge,a⟩
    have c := T.property.monotone b
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at c
    exact hij.not_ge c
  · exact Or.inl e

theorem major (h : k=d*v) (hd : height s≤d) (hv : width s≤v) :
    positions hd hv = ⇑(Grid.cell h) :=
  (Grid.rank_unique toLex _ _ ((loc_bijective h hd hv).comp
    (standardize (highest s hd)).val.symm.bijective) (increasing hd hv) (Grid.ordered h)).symm

theorem quotient (h : k=d*v) (hd : height s≤d) (hv : width s≤v) (j : Fin k) :
    ((SchurBasis.μ (highest s hd)).val j).val = j.val/v := by
  change (letters (highest s hd) j).val = _
  rw [← first_letter hd hv,major h hd hv]
  rfl

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Highest Digits
section

/-! All constant registers of the first rectangular branch are
ordinary integer functions of the four binary indices. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}

theorem weight (h : n=d*v) (i : Item n d v) (j : Fin n) :
    ((pad i.last (SchurBasis.μ i.top).val) j).val = j.val/v := by
  have t : j.val < i.last.val := j.isLt.trans_eq i.size.symm
  unfold Item.last at *
  rw [pad,dif_pos t,Fin.val_castLE]
  exact quotient (i.size.trans h) i.L.hr i.L.wr ⟨j.val,t⟩

theorem pair (h : n=d*v) (i : Item n d v) (j : Fin n) :
    (field (complete i) j 0).val = j.val/v ∧
    (field (complete i) j 1).val = j.val%v := by
  have t : j.val < i.last.val := j.isLt.trans_eq i.size.symm
  let l : Fin i.last.val := ⟨j.val,t⟩
  have f := congrFun (major (i.size.trans h) i.L.hr i.L.wr) l
  have a := congrArg (fun z => z.1.val) f
  have b := congrArg (fun z => z.2.val) f
  unfold complete
  unfold Item.last at *
  rw [RectCreate.occupied _ _ _ _ j t,RectCreate.occupied _ _ _ _ j t]
  exact ⟨a,b⟩

theorem tail (i : Item n d v) (j : Fin n) :
    (field (complete i) j 2).val =
      (if j.val < i.l.val then (field (initial i) j 0).val else (RectWire.order i j).2.val) ∧
    (field (complete i) j 3).val =
      (if j.val < i.l.val then (field (initial i) j 1).val else (RectWire.order i j).1.val) := by
  by_cases t : j.val < i.l.val
  · obtain ⟨a,b⟩ := RectCreate.p_fields i j t
    rw [if_pos t,if_pos t,a,b]
    trivial
  · rw [if_neg t,if_neg t]
    exact RectCreate.tail_fields i j (Nat.le_of_not_lt t)

end FourierSchur.RecursiveCompiler.Top

end
end
