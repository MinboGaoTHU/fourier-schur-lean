import FourierSchur.Recursion.RowCost

-- Recursive Compiler Row Bounds
section

/-! Binary addresses for all spectator blocks and the padded Fourier call. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model InteractionLayerNext EffectiveLibraryBits SmallUniform
open RowRecursionPrint (bits_fast digit_fast)
open BitCircuit (width_function width_product)
open RectRegisters (A)
open SchurVariable (u t)
variable {M N D V : ℕ → ℕ} {F S C : ℕ → Box}

theorem path_width (n : Fast N) (d : Fast D) : Fast (fun i => t (N i) (D i)) := by
  simp only [t,Tableaux.Word,width_function,RectCreate.fin_width,Fintype.card_fin]
  exact nprod n (digit_fast (nplus d n))

theorem label_width (n : Fast N) (d : Fast D) (v : Fast V) :
    Fast (fun i => tag (N i) (D i) (V i)) := by
  simp only [tag,RectCreate.Meta,Tableaux.Word,width_product,width_function,
    RectCreate.fin_width,Fintype.card_fin]
  have a := nprod n (digit_fast (nplus v n))
  have b := nprod n (digit_fast (nplus d n))
  exact nplus (recordSize_fast.comp n) (nplus (bits_fast n) (nplus a (nplus a (nplus b b))))

theorem word_width (n : Fast N) (d : Fast D) :
    Fast (fun i => A (N i) (D i)) := by
  change Fast (fun i => Nat.clog 2 (N i+1) + Fintype.card (Fin (N i))*Nat.clog 2 (D i))
  simp only [Fintype.card_fin]
  exact nplus (bits_fast n) (nprod n (digit_fast d))

theorem invoke (n : Fast N) (d : Fast D) (hc : Printed C) (hf : Printed F) :
    Printed (fun i => fj (N i) (D i) (C i) (F i)) :=
  chain_printed hc (leave_printed (bits_fast n) (leave_printed (path_width n d) hf))

theorem reverse (h : Printed S) : Printed (fun i => InteractionLayerNext.Rows.directed (S i) true) :=
  ⟨h.1,h.2.2,TMAdjoint.uniform_dagger h.2.2⟩

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end

-- Recursive Compiler Child Result
section

/-! A single printer for the complete rectangle schedule. Both column
offsets, both inverse calls and the forward call are computed from the
same precision-independent address functions. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model InteractionLayerNext EffectiveLibraryBits SmallUniform
variable {M N D V : ℕ → ℕ} {F S : ℕ → Box} {P : ℕ → Parts}

structure Generated (P : ℕ → Parts) : Prop where
  prepare : Printed (fun i => (P i).create)
  wire : Printed (fun i => (P i).coset)
  middle : Printed (fun i => (P i).hodge)
  replace : Printed (fun i => (P i).replace)
  output : Printed (fun i => (P i).change)

theorem joined (n : Fast N) (d : Fast D) (v : Fast V) (hp : Generated P) (hs : Printed S) :
    Printed (fun i => Explicit.join (N i) (D i) (V i) (P i) (S i)) := by
  have t := label_width n d v
  have a : Printed (fun i => first (N i) (D i) (V i) (S i)) :=
    leave_printed t (reverse hs)
  have b : Printed (fun i => column (N i) (D i) (S i)) :=
    leave_printed (word_width n d) hs
  exact chain_printed (chain_printed (chain_printed hp.prepare a) hp.middle)
    (chain_printed (chain_printed (leave_printed t b) hp.replace) (reverse b))

theorem assembly (m : Fast M) (d : Fast D) (v : Fast V)
    (hm : ∀ i, 1≤M i) (hn : ∀ i, 1≤D i*V i) (hp : Generated P) (hf : Printed F) :
    Printed (fun i => circuit (hm i) (hn i) (P i) (F i)) := by
  have n := nprod d v
  have g := Frames.print m n hm hn
  have a : Printed (fun i => front (hm i) (hn i)) :=
    ⟨Frames.room_fast m n,g,TMAdjoint.uniform_dagger g⟩
  have b := joined n d v hp (invoke n d hp.wire hf)
  exact chain_printed (chain_printed a b) hp.output

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end

-- Recursive Compiler Uniform
section

/-! An integer precision field computed without evaluating a real
ceiling at run time. The same raw circuit serves all width cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model EffectiveLibraryBits SmallUniform
open InteractionLayerNext (Printed)
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrice (tolerance)

def precision (N n : ℕ) := bits n + 3 + 2*N
def address (N n : ℕ) := Nat.pair n (precision N n)
def callAt (N n : ℕ) : Box := ⟨rawWidth (address N n),rawCapacity (address N n)⟩

theorem callAt_print {N M : ℕ → ℕ} (hN : Fast N) (hm : Fast M) :
    Printed (fun q => callAt (N q) (M q)) := by
  have a : Fast (fun q => address (N q) (M q)) :=
    TMPair.pair.comp (hm.pair (nplus (nplus (bits_fast hm) (fast_const 3)) (nprod (fast_const 2) hN)))
  have p : Printed (fun i => ⟨rawWidth i,rawCapacity i⟩) := capacityPrinted.2
  exact p.reindex a

theorem accuracy {A : ℝ} {N L : ℕ} (hN : (A+1)*L ≤ N) (n : ℕ) :
    (rawCount (address N n):ℝ)*((2:ℝ)^(address N n).unpair.2)⁻¹ ≤ tolerance A L/8 := by
  have h : (n:ℝ) ≤ 2^bits n := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1<2) (n+1))
  have hx : Real.exp ((A+1)*L) ≤ (2:ℝ)^(2*N) := by
    apply (Real.exp_le_exp.mpr hN).trans
    rw [pow_mul,← mul_one (N:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have hn : (↑(n-1:ℕ):ℝ) ≤ 2^bits n := (Nat.cast_le.mpr (Nat.sub_le n 1)).trans h
  simp only [rawCount,address,Nat.unpair_pair,precision,pow_add,tolerance,Real.exp_neg]
  rw [← div_eq_mul_inv,← one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2^bits n*(2^(2*N)*8:ℝ) := by gcongr
    _ = _ := by ring

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end

-- Recursive Compiler Signal
section

/-! Circuit hardware for the rectangular Fourier call. Read the precision
and capacity directly from the fixed packed row address. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Binary
open Model EffectiveLibraryBits SmallUniform
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (width delta tolerance)
open RowExtension.Integrated (fields fields_fast)
open RectRegisters (W)
variable {A : ℝ} {N n v L : ℕ}

theorem action (h : (A+1)*L≤N) (n v : ℕ) :
    ∃ hw : W n ≤ (callAt N n).1,
      Restricted.Action (F:=callAt N n) v hw (tolerance A L / 8) := by
  have e : n = (address N n).unpair.1 := by simp [address]
  have hw : W n ≤ (callAt N n).1 := pairFit n (precision N n)
  have u := both_of_packet (rawCapacity_action (address N n)) (accuracy h n) le_rfl
  have y := PacketBoth.retarget e hw u
  exact ⟨hw,Ledger.restricted_call (F:=callAt N n) hw y v⟩

def actual (z : ℕ) : Box := callAt z.unpair.1.unpair.1 ((fields z).2.2 * requested z)

theorem requested_fast : Fast requested := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  exact RowHalvingPrint.width_fast fields_fast.fst u sw.snd

theorem printed : Printed actual :=
  callAt_print (TMPair.unpair.comp TMPair.unpair.fst).fst (nprod fields_fast.snd.snd requested_fast)

theorem decode (N L M u s w : ℕ) :
    actual (pack N L M u s w) = callAt N (2*delta L u * width M u w) := by
  simp only [actual,InteractionLayerNext.Rows.pack,fields,requested,Nat.unpair_pair]

end FourierSchur.RecursiveCompiler.Direct.Explicit.Binary

end
end
