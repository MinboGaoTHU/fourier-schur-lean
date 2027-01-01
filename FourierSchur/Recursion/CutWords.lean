import FourierSchur.Recursion.CutPair

-- Recursive Compiler Cut Words
section

/-! The three printed output formats use the same row generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

theorem word_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => wordSize (f q) (g q)) :=
  nplus (RowRecursionPrint.bits_fast hf) (digitLength_fast hf hg)
theorem short_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => short (f q) (g q)) :=
  nplus (recordSize_fast.comp hf) (word_fast hf hg)
theorem two_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => two (f q) (g q)) :=
  nplus (recordSize_fast.comp hf) (nplus (word_fast hf hg) (word_fast hf hg))
theorem wide_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun q => wide (f q) (g q) (u q)) :=
  nplus (recordSize_fast.comp hf) (nplus (digitLength_fast hf hg)
    (nplus (digitLength_fast hf (nplus hg hf)) (digitLength_fast hf (nplus hu hf))))

theorem xs_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => xs (f q) (g q)) :=
  fun {_} hj {_} hk => chosen_fast (start_fast hf hg) (index_fast.comp hg) hj hk
theorem ys_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => ys (f q) (g q)) :=
  fun {_} hj {_} hk => chosen_fast (startY_fast hf hg) (index_fast.comp (nplus hg hf)) hj hk
theorem ms_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => ms (f q) (g q) (u q)) :=
  fun {_} hj {_} hk => chosen_fast (startM_fast hf hg) (index_fast.comp (nplus hu hf)) hj hk

theorem expand_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2 ≤ f q) (rev : Bool) :
    BinaryPrinted (fun q => expand (hn q) (g q) (u q) rev) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  have c := hu.comp TMPair.unpair.fst
  exact ⟨count_fast hf hg hu,program_fast a b c rev false,
    joinAt_fast (recordSize_fast.comp a) (fun {_} h => h)
      (joinAt_fast (digitLength_fast a b) (interleave_fast (index_fast.comp b) (xs_fast a b))
        (joinAt_fast (digitLength_fast a (nplus b a))
          (interleave_fast (index_fast.comp (nplus b a)) (ys_fast a b))
          (interleave_fast (index_fast.comp (nplus c a)) (ms_fast a b c))))⟩

theorem shrink_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2 ≤ f q) :
    BinaryPrinted (fun q => shrink (hn q) (g q) (u q)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  have c := hu.comp TMPair.unpair.fst
  exact ⟨count_fast hf hg hu,program_fast a b c true true,
    joinAt_fast (recordSize_fast.comp a) (fun {_} h => h)
      (joinAt_fast (RowRecursionPrint.bits_fast a) (fixedWord_fast (zero_fast a b) a)
        (interleave_fast (index_fast.comp b) (xs_fast a b)))⟩

theorem compress_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2 ≤ f q) :
    BinaryPrinted (fun q => compress (hn q) (g q) (u q)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  have c := hu.comp TMPair.unpair.fst
  have j := RowRecursionPrint.bits_fast a
  have t : TableBits (fun q : ℕ => Grid.header (f q.unpair.1)) :=
    fun {_} hi => wordAt_fast (fast_const 0) j (fast_const 0) hi
  exact ⟨count_fast hf hg hu,program_fast a b c false true,
    joinAt_fast (recordSize_fast.comp a) (fun {_} h => h)
      (joinAt_fast (word_fast a b)
        (joinAt_fast j t (interleave_fast (index_fast.comp b) (xs_fast a b)))
        (joinAt_fast j t (interleave_fast (index_fast.comp b) (ys_fast a b))))⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Packet
section

/-! Zero-gate prefix projections for the ordinary tagged inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

def grab (n d : ℕ) (rev : Bool) :=
  let l := W n + B n
  joinAt (W n) id (joinAt (digitLength n d) (fun j => l+j)
    (fun j => (if rev then l else W n+wordSize n d+B n)+j))

def source (n d : ℕ) (rev : Bool) := if rev then short n d else two n d

theorem grab_ready (n d : ℕ) (rev : Bool) :
    Accepts (source n d rev) (size n d) (grab n d rev) := by
  have a : wordSize n d = B n + digitLength n d := rfl
  have b : pairSize n d = wordSize n d + wordSize n d := rfl
  apply join_safe
  · intro j hj
    change j < _
    unfold source short two
    split <;> omega
  apply join_safe
  · intro j hj
    dsimp only
    unfold source short two
    split <;> omega
  · intro j hj
    dsimp only
    unfold source short two
    split_ifs <;> omega

def route (hn : 2≤n) (d : ℕ) (rev : Bool) : BinaryMap (source n d rev) (size n d) :=
  BinaryMap.wiring (size_pos hn d) _ (grab_ready n d rev)

theorem single_run (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) : ComputesBits (route hn d true) (whole hd i x z) (single hd i x z) := by
  intro y h _
  obtain ⟨a,b⟩ := at_join.mp h
  rw [Nat.zero_add] at b
  obtain ⟨_,u⟩ := at_join.mp b
  exact (reads_seq a).joined ((reads_at u).joined (reads_at u))

theorem twins_init (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (route hn d false) (double hd i x z) (twins hd i x z) := by
  intro y h _
  obtain ⟨a,b⟩ := at_join.mp h
  rw [Nat.zero_add] at b
  obtain ⟨c,t⟩ := at_join.mp b
  exact (reads_seq a).joined ((reads_at (at_join.mp c).2).joined (reads_at (at_join.mp t).2))

theorem grab_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    TableBits (fun q => grab (f q) (g q) rev) := by
  have a := recordSize_fast.comp hf
  have b := RowRecursionPrint.bits_fast hf
  have c : Fast (fun q => if rev then W (f q) + B (f q)
      else W (f q)+wordSize (f q) (g q)+B (f q)) := by
    cases rev
    · exact nplus (nplus a (word_fast hf hg)) b
    · exact nplus a b
  intro i hi
  exact joinAt_fast a (fun {_} h => h) (joinAt_fast (digitLength_fast hf hg)
    (fun {_} h => nplus (nplus a b) h) (fun {_} h => nplus c h)) hi

theorem route_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (rev : Bool) :
    BinaryPrinted (fun q => route (hn q) (g q) rev) :=
  ⟨fast_const 0,firstPair_fast,grab_fast (hf.comp TMPair.unpair.fst)
    (hg.comp TMPair.unpair.fst) rev⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Slices
section

/-! Low-bit wiring for inverse calls has no dependency on the content or length. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

def croppedAt (p n d : ℕ) := interleave (bits d) (wordAt p (bits (d+n)))

theorem cropped_read (hk : k≤n) (m : Word k d)
    (hx : AtBits y p (data (CosetPad.pad hk m))) :
    Reads y (croppedAt p n d) (cropped hk m) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (bits d) ≃ Fin (digitLength n d)).surjective i
  rw [cropped,SchurCode.pack_bit]
  change y (croppedAt p n d (l.val+bits d*j.val)) = _
  rw [croppedAt,Nat.add_comm l.val,interleave_position _ _ _ l.isLt]
  exact digitLetters_read hx j l.val (l.isLt.trans_le (Nat.clog_mono_right 2 (Nat.le_add_right d n)))

def pull (n d : ℕ) := joinAt (W n) id
  (joinAt (digitLength n d) (fun j => W n+j) (croppedAt (W n+digitLength n d) n d))

theorem pull_ready (n d v : ℕ) : Accepts (wide n d v) (size n d) (pull n d) := by
  have h : W n + digitLength n d + n*bits (d+n) ≤ wide n d v := by
    change W n + digitLength n d + digitLength n (d+n) ≤ _
    unfold wide Complement.inputSize Alternating.post
    omega
  apply join_safe (fun j hj => hj.trans_le (Nat.le_add_right _ _))
  apply join_safe
  · intro j hj
    change W n+j < _
    omega
  · apply interleave_safe
    intro j hj l hl
    exact (wordAt_before (W n+digitLength n d) n (bits (d+n)) j hj l
      (hl.trans_le (Nat.clog_mono_right 2 (Nat.le_add_right d n)))).trans_le h

def dropHigh (hn : 2≤n) (d v : ℕ) : BinaryMap (wide n d v) (size n d) :=
  BinaryMap.wiring (size_pos hn d) _ (pull_ready n d v)

theorem back_run (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) : ComputesBits (dropHigh hn d v) (before hd i x z) (back hd i x z) := by
  intro y h _
  obtain ⟨a,b⟩ := at_join.mp h
  rw [Nat.zero_add] at b
  obtain ⟨c,t⟩ := at_join.mp b
  exact (reads_seq a).joined ((reads_at c).joined (cropped_read (bound i true) z (at_join.mp t).1))

theorem undo_init (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (dropHigh hn d v) (after hd i x z) (undo hd i x z) := by
  intro y h _
  obtain ⟨a,b⟩ := at_join.mp h
  rw [Nat.zero_add] at b
  obtain ⟨c,t⟩ := at_join.mp b
  exact (reads_seq a).joined ((reads_at c).joined (cropped_read (bound i false) z (at_join.mp t).1))

theorem drop_print (hf : Fast f) (hg : Fast g) (u : ℕ → ℕ) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => dropHigh (hn q) (g q) (u q)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  have c := recordSize_fast.comp a
  have j := digitLength_fast a b
  exact ⟨fast_const 0,firstPair_fast,joinAt_fast c (fun {_} h => h)
    (joinAt_fast j (fun {_} h => nplus c h)
      (interleave_fast (index_fast.comp b) (wordAt_fast (nplus c j) (index_fast.comp (nplus b a)))))⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Pad
section

/-! Complete Boolean maps between the paper registers and the two Hodge interfaces. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

def unzip (hn : 2≤n) (d v : ℕ) : BinaryMap (short n d) (wide n d v) :=
  (expand hn d v true).comp (route hn d true)
def zip (hn : 2≤n) (d v : ℕ) : BinaryMap (wide n d v) (short n d) :=
  (shrink hn d v).comp (dropHigh hn d v)
def spread (hn : 2≤n) (d v : ℕ) : BinaryMap (two n d) (wide n d v) :=
  (expand hn d v false).comp (route hn d false)
def collect (hn : 2≤n) (d v : ℕ) : BinaryMap (wide n d v) (two n d) :=
  (compress hn d v).comp (dropHigh hn d v)

theorem unzip_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :
    ComputesBits (unzip hn d v) (whole hd i x z) (before hd i x z) := by
  refine ComputesBits.comp (Q:=expand hn d v true) ?_ (single_run hn hd i x z)
  intro y hx e
  have t := (at_join.mp hx).1
  exact front_read hd hv i x z hx (read h hd' hv (i:=i) t e)

theorem zip_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :
    ComputesBits (zip hn d v) (before hd i x z) (whole hd i x z) := by
  refine ComputesBits.comp (Q:=shrink hn d v) ?_ (back_run hn hd i x z)
  intro y hx e
  exact whole_read hd i x z hx (read h hd' hv (i:=i) (at_join.mp hx).1 e)

theorem spread_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (spread hn d v) (double hd i x z) (after hd i x z) := by
  refine ComputesBits.comp (Q:=expand hn d v false) ?_ (twins_init hn hd i x z)
  intro y hx e
  exact pair_read hd hv i x z hx (read h hd' hv (i:=i) (at_join.mp hx).1 e)

theorem collect_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (collect hn d v) (after hd i x z) (double hd i x z) := by
  refine ComputesBits.comp (Q:=compress hn d v) ?_ (undo_init hn hd i x z)
  intro y hx e
  exact double_read hd i x z hx (read h hd' hv (i:=i) (at_join.mp hx).1 e)

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Assemble
section

/-! Reversible conversion with clean ancillas on both sides of the alternating transform. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

open Direct.Explicit.Lane (upper lower)
def unpack (hn : 2≤n) (d v : ℕ) : Box :=
  ⟨bridgeRoom (unzip hn d v) (zip hn d v),codec (unzip hn d v) (zip hn d v)⟩
def repack (hn : 2≤n) (d v : ℕ) : Box :=
  ⟨bridgeRoom (collect hn d v) (spread hn d v),codec (collect hn d v) (spread hn d v)⟩

theorem unpack_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n) :
    PortAction (unpack hn d v).2 (upper (n:=n) (v:=v) hd) (Complement.left hd) 0 := by
  apply Complement.open_action (P:=unpack hn d v)
  have t := bridgeSpan (unzip hn d v) (zip hn d v)
  refine PortAction.of_exact ((Nat.le_add_right ..).trans t) ((Nat.le_add_left ..).trans t) ?_
  intro j
  exact codec_run (unzip_run hn h hd hd' hv j.1 j.2.1 j.2.2)
    (zip_run hn h hd hd' hv j.1 j.2.1 j.2.2)

theorem repack_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n) :
    PortAction (repack hn d v).2 (Complement.right (n:=n) (v:=v) hd) (lower hd) 0 := by
  apply Complement.close_action (P:=repack hn d v)
  have t := bridgeSpan (collect hn d v) (spread hn d v)
  refine PortAction.of_exact ((Nat.le_add_right ..).trans t) ((Nat.le_add_left ..).trans t) ?_
  intro j
  exact codec_run (collect_run hn h hd hd' hv j.1 j.2.1 j.2.2)
    (spread_run hn h hd hd' hv j.1 j.2.1 j.2.2)

theorem unpack_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun q => unpack (hn q) (g q) (u q)) := by
  have a := short_fast hf hg
  have b := wide_fast hf hg hu
  have c := size_fast hf hg
  have s := (expand_print hf hg hu hn true).comp (route_print hf hg hn true) a c
  have t := (shrink_print hf hg hu hn).comp (drop_print hf hg u hn) b c
  have p := codec_print a b s t
  exact ⟨bridgeRoom_fast a b s t,p,TMAdjoint.uniform_dagger p⟩

theorem repack_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun q => repack (hn q) (g q) (u q)) := by
  have a := two_fast hf hg
  have b := wide_fast hf hg hu
  have c := size_fast hf hg
  have s := (expand_print hf hg hu hn false).comp (route_print hf hg hn false) a c
  have t := (compress_print hf hg hu hn).comp (drop_print hf hg u hn) b c
  have p := codec_print b a t s
  exact ⟨bridgeRoom_fast b a t s,p,TMAdjoint.uniform_dagger p⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Deploy
section

/-! Physical middle circuit on the original input and output registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

open Direct.Explicit.Lane (upper lower)
def middle (hn : 2≤n) (d v q : ℕ) : Box :=
  chain (unpack hn d v) (chain (Complement.transform hn d v q) (repack hn d v))

theorem middle_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n) (hq : 0<q) :
    PortAction (middle hn d v q).2 (upper (n:=n) (v:=v) hd) (lower hd) (Complement.error q) := by
  have u := chain_action (c:=Complement.transform hn d v q) (c':=repack hn d v)
    (Complement.transform_run hn h hd hd' hv hq) (repack_run hn h hd hd' hv)
  have e := chain_action (c:=unpack hn d v)
    (c':=chain (Complement.transform hn d v q) (repack hn d v))
    (unpack_run hn h hd hd' hv) u
  rw [add_zero,zero_add] at e
  exact e

theorem middle_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (hn : ∀ i, 2≤f i) :
    Printed (fun j => middle (hn j) (g j) (u j) (l j)) :=
  chain_printed (unpack_print hf hg hu hn)
    (chain_printed (Complement.transform_print hf hg hu hl hn) (repack_print hf hg hu hn))

theorem middle_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (middle hn d v q).2.length ≤
      4*Alternating.price n (v+n) q + 210000*Grid.scale n := by
  have h := Complement.transform_cost hn hd hv q
  have a := count_cost hn hd hv
  obtain ⟨_,b,c,t⟩ := widths hn hd hv
  have s : (unpack hn d v).2.length ≤
      12*((0+count n d v)+(0+count n d v))+short n d+2*wide n d v :=
    codec_fee (unzip hn d v) (zip hn d v)
  have w : (repack hn d v).2.length ≤
      12*((0+count n d v)+(0+count n d v))+wide n d v+2*two n d :=
    codec_fee (collect hn d v) (spread hn d v)
  unfold middle
  rw [InteractionLayerNext.chain_length,InteractionLayerNext.chain_length]
  omega

end FourierSchur.RecursiveCompiler.CutWords

end
end
