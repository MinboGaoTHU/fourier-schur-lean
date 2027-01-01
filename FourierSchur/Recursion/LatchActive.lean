import FourierSchur.Recursion.LatchInvert

-- Recursive Compiler Latch Active
section

/-! Whole guarded program including the unguarded basis change, the split and the exact length test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open InteractionLayerNext.Order (column)
open CutLaw (act)
open AppendInsert (upperWords)
def install (hm : 1≤M) (hn : r+d≤2*M) (v : ℕ) (c f m g : Cell) :=
  chain (leave (Stage.pairSize M) c) (chain (separator hm hn)
    (latch (remaining hm d v f m g) (sized hm d v f m g) v))

theorem stages (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (ht : 0<t)
    (he : 0≤ε) (v : ℕ) (c f m g : Cell)
    (hc : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1≤r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1≤r+d by omega) t) ε)
    (hf : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1≤d by omega) t)
      (InteractionLayerNext.Order.column (show 1≤d by omega) 1) ε)
    (hp : ∀ ψ : Words (Source M r d h w),
      ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ ε*‖ψ‖)
    (Y : Words (Source M r d h w) → Space n)
    (hr : ∀ ψ, Maps (chain m g) (narrow hd 1 t v ψ) (Y ψ) (5*ε*‖ψ‖))
    (o : Words (Source M r d h w)) (ho : ‖o‖ = 1)
    (hi : Maps (separator hm hn) (entry hd t o)
      (ket (zeros (Resize.size (Stage.header M) M d))) 0)
    (hy : Y o = ket (zeros n)) :
    ∀ ψ, Maps (install hm hn v c f m g) (entry hd 1 ψ) (Y ψ) (15*ε*‖ψ‖) := by
  let z := remaining hm d v f m g
  have tail (ψ : Words (Source M r d h w)) :
      Maps z (full hd t t v ψ) (Y ψ) (6*ε*‖ψ‖) := by
    have a := (pieces hm hd hn ht he v ψ c f hc hf (hp ψ)).2.2
    exact (a.seq (hr ψ)).weaken (le_of_eq (by ring))
  have rest : Rest z.2 (7*ε) := by
    have a := (pieces hm hd hn ht he v o c f hc hf (hp o)).2.1
    have b := tail o
    rw [hy] at b
    have p := vacuum hm hd hn t v o hi a b
    rwa [ho,mul_one,mul_one,show ε+6*ε=7*ε by ring] at p
  intro ψ
  obtain ⟨a,b,_⟩ := pieces hm hd hn ht he v ψ c f hc hf (hp ψ)
  have p := latch_run (sized hm d v f m g) hm hd t v ψ rest (tail ψ)
  refine (a.seq (b.seq p)).weaken ?_
  linarith [mul_le_mul_of_nonneg_right (full_norm hm hd hn ht v ψ) he]

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Pay
section

/-! Charge the two actual uses of the suffix, the stored flag and the common work bank. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

theorem partial_cost (a b : Cell) :
    amount a ≤ amount (chain a b) ∧ amount b ≤ amount (chain a b) := by
  unfold amount
  rw [InteractionLayerNext.chain_length,InteractionLayerNext.chain_width]
  omega

theorem install_cost (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M) (c f m g : Cell) :
    amount (install hm hn v c f m g) ≤
      9*(AppendRoute.fee M+amount c+amount f+amount m+amount g) +
        12*RowRecursionPrint.count (RowRecursionPrint.bits M)+55 := by
  let a := leave (Stage.pairSize M) c
  let b := separator hm hn
  let j := decoding hm d v f
  let z := remaining hm d v f m g
  have k : amount (chain a (chain b j)) ≤ AppendRoute.fee M+amount c+amount f :=
    pass_bill hm hn hv c f
  have h := partial_cost a (chain b j)
  have l := partial_cost b j
  have u : amount z ≤ amount j+(amount m+amount g) :=
    (amount_chain j (chain m g)).trans (Nat.add_le_add_left (amount_chain m g) _)
  have t := latch_cost z (sized hm d v f m g) v
  apply (amount_chain a (chain b (latch z (sized hm d v f m g) v))).trans
  apply (Nat.add_le_add_left (amount_chain b (latch z (sized hm d v f m g) v)) _).trans
  omega

open InteractionLayerNext.Order (column)
theorem less {A : ℝ} {L : ℕ} (hL : 7≤(L:ℝ)) :
    15*RowRecursionPrice.tolerance A L ≤ Real.exp (-A*L) := by
  have t : (15:ℝ) ≤ Real.exp L := by
    apply le_trans _ (Real.exp_le_exp.mpr hL)
    have u : (2:ℝ)^7 ≤ Real.exp 7 := by
      have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
        (Real.exp_one_gt_d9.le.trans' (by norm_num)) 7
      simpa [← Real.exp_nat_mul] using a
    exact le_trans (by norm_num) u
  apply le_trans (mul_le_mul_of_nonneg_right t (by unfold RowRecursionPrice.tolerance;positivity))
  unfold RowRecursionPrice.tolerance
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1;ring)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Shell
section

/-! Synthesize the guarded circuit for varying row dimensions, including arbitrary reindexing. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open RowExtension.Integrated (fields fields_fast)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input width delta retained)
open Direct.Explicit.Lane (dispatch dispatch_print)
variable {C D E F₀ T : ℕ → Cell} {L N s : ℕ}

theorem install_print (hm : Fast f) (hr : Fast g) (hd : Fast u) (hv : Fast l)
    (h : ∀ j, 1≤f j) (b : ∀ j, g j+u j≤2*f j)
    (hc : Printed C) (hf : Printed F₀) (he : Printed E) (ht : Printed T) :
    Printed (fun j => install (h j) (b j) (l j) (C j) (F₀ j) (E j) (T j)) := by
  have a := Stage.header_fast hm
  have n := nprod hd hv
  have p : Printed (fun j => cutter (h j) (u j) (u j*l j)) := by
    have t := Cut.print a hm n hd (fun j => Stage.tagPos (h j))
    exact ⟨nplus (Cut.room_fast a hm n hd) (fast_const 3),t,TMAdjoint.uniform_dagger t⟩
  have ret := chain_printed (chain_printed (leave_printed a hf) p) (chain_printed he ht)
  exact chain_printed (leave_printed (Stage.pairSize_fast hm) hc)
    (chain_printed (RowExtension.Integrated.binary hm hr hd h b)
      (latch_print hm hd hv ret (fun j => sized (h j) (u j) (l j) (F₀ j) (E j) (T j))))

def load (M r d v : ℕ) (c f m g : Cell) :=
  install (M:=RowExtension.Integrated.expand M r d) (le_max_left _ _)
    (RowExtension.Integrated.room M r d) v c f m g

theorem load_eq (hm : 1≤M) (hn : r+d≤M) (v : ℕ) (c f m g : Cell) :
    load M r d v c f m g = install hm (by omega : r+d≤2*M) v c f m g := by
  have a (N : ℕ) (hp : 1≤N) (hq : r+d≤2*N) (e : N=M) :
      install hp hq v c f m g = install hm (by omega : r+d≤2*M) v c f m g := by
    subst N; rfl
  exact a _ _ _ (by unfold RowExtension.Integrated.expand;omega)

def pipeline (T E : ℕ → Cell) (z : ℕ) : Cell :=
  let a := fields z
  load a.1 a.2.1 a.2.2 (Direct.requested z)
    (execute T 0 z) (execute T 1 z) (Insertion.work E dispatch z) (Tail.printer T z)

theorem pipeline_print {z : ℕ → ℕ} (hz : Fast z) (hb : Small (fun q => (z q).unpair.1.unpair.1))
    (ht : Printed T) (he : Printed (fun q => E (z q))) :
    Printed (fun q => pipeline T E (z q)) := by
  have r := fields_fast.snd.fst.comp hz
  have d := fields_fast.snd.snd.comp hz
  have m := max_fast (fast_const 1) (max_fast (fields_fast.fst.comp hz) (nplus r d))
  exact install_print m r d (Direct.Explicit.Binary.requested_fast.comp hz)
    (fun _ => le_max_left _ _) (fun j =>
      RowExtension.Integrated.room (fields (z j)).1 (fields (z j)).2.1 (fields (z j)).2.2)
    ((InteractionLayerNext.Rows.execute_printed ht 0).reindex hz)
    ((InteractionLayerNext.Rows.execute_printed ht 1).reindex hz)
    (Insertion.rework (E:=E) (F:=dispatch) hz he (dispatch_print hz hb))
    ((Tail.printed ht).reindex hz)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Program
section

/-! Decode the printed address into the exact algorithm with its actual recursive input. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open RowExtension.Integrated (fields fields_fast)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input width delta retained)
open Direct.Explicit.Lane (dispatch dispatch_print)
variable {C D E F₀ T : ℕ → Cell} {L N s : ℕ}

theorem generated (ht : Printed T) (he : Printed E) :
    Printed (fun q => pipeline T E (Insertion.timestamp q)) :=
  pipeline_print Insertion.timestamp_fast Insertion.timestamp_small ht
    (he.reindex Insertion.timestamp_fast)

theorem on_request (x : Input L M r s w) (T E : ℕ → Cell) (N : ℕ) :
    let z := pack N L M r s w
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
    let d := 2*delta L r
    let v := width M r w
    pipeline T E (Insertion.timestamp (pack (2^N) L M r s w)) =
      install hm (by unfold d; omega : retained L r+d≤2*M) v
        (execute T 0 z) (execute T 1 z) (Insertion.work E dispatch z) (Tail.printer T z) := by
  intro z hm hn d v
  rw [Insertion.timestamp_at]
  have e : fields z = (M,retained L r,d) := by simp only [fields,z,d,pack,Nat.unpair_pair]
  have h : Direct.requested z = v := by
    simp only [Direct.requested,fields,z,v,pack,Nat.unpair_pair]
  have g : load (fields z).1 (fields z).2.1 (fields z).2.2 (Direct.requested z)
      (execute T 0 z) (execute T 1 z) (Insertion.work E dispatch z) (Tail.printer T z) =
      load M (retained L r) d v (execute T 0 z) (execute T 1 z)
        (Insertion.work E dispatch z) (Tail.printer T z) := by rw [e,h]
  exact g.trans (load_eq hm hn _ _ _ _ _)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
