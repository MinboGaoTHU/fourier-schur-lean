import Reference.Recursion.CutPair

-- Recursive Compiler Cut Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem word_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => wordSize (f q) (g q)) := by sorry

theorem short_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => short (f q) (g q)) := by sorry

theorem two_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => two (f q) (g q)) := by sorry

theorem wide_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun q => wide (f q) (g q) (u q)) := by sorry

theorem xs_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => xs (f q) (g q)) := by sorry

theorem ys_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => ys (f q) (g q)) := by sorry

theorem ms_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => ms (f q) (g q) (u q)) := by sorry

theorem expand_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2 ≤ f q) (rev : Bool) :
    BinaryPrinted (fun q => expand (hn q) (g q) (u q) rev) := by sorry

theorem shrink_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2 ≤ f q) :
    BinaryPrinted (fun q => shrink (hn q) (g q) (u q)) := by sorry

theorem compress_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2 ≤ f q) :
    BinaryPrinted (fun q => compress (hn q) (g q) (u q)) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (source n d rev) (size n d) (grab n d rev) := by sorry

def route (hn : 2≤n) (d : ℕ) (rev : Bool) : BinaryMap (source n d rev) (size n d) :=
  BinaryMap.wiring (size_pos hn d) _ (grab_ready n d rev)

theorem single_run (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) : ComputesBits (route hn d true) (whole hd i x z) (single hd i x z) := by sorry

theorem twins_init (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (route hn d false) (double hd i x z) (twins hd i x z) := by sorry

theorem grab_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    TableBits (fun q => grab (f q) (g q) rev) := by sorry

theorem route_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (rev : Bool) :
    BinaryPrinted (fun q => route (hn q) (g q) rev) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Slices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads y (croppedAt p n d) (cropped hk m) := by sorry

def pull (n d : ℕ) := joinAt (W n) id
  (joinAt (digitLength n d) (fun j => W n+j) (croppedAt (W n+digitLength n d) n d))

theorem pull_ready (n d v : ℕ) : Accepts (wide n d v) (size n d) (pull n d) := by sorry

def dropHigh (hn : 2≤n) (d v : ℕ) : BinaryMap (wide n d v) (size n d) :=
  BinaryMap.wiring (size_pos hn d) _ (pull_ready n d v)

theorem back_run (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) : ComputesBits (dropHigh hn d v) (before hd i x z) (back hd i x z) := by sorry

theorem undo_init (hn : 2≤n) (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (dropHigh hn d v) (after hd i x z) (undo hd i x z) := by sorry

theorem drop_print (hf : Fast f) (hg : Fast g) (u : ℕ → ℕ) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => dropHigh (hn q) (g q) (u q)) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (unzip hn d v) (whole hd i x z) (before hd i x z) := by sorry

theorem zip_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :
    ComputesBits (zip hn d v) (before hd i x z) (whole hd i x z) := by sorry

theorem spread_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (spread hn d v) (double hd i x z) (after hd i x z) := by sorry

theorem collect_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) (x z : Word i.l.val d) :
    ComputesBits (collect hn d v) (after hd i x z) (double hd i x z) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PortAction (unpack hn d v).2 (upper (n:=n) (v:=v) hd) (Complement.left hd) 0 := by sorry

theorem repack_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n) :
    PortAction (repack hn d v).2 (Complement.right (n:=n) (v:=v) hd) (lower hd) 0 := by sorry

theorem unpack_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun q => unpack (hn q) (g q) (u q)) := by sorry

theorem repack_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun q => repack (hn q) (g q) (u q)) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Deploy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PortAction (middle hn d v q).2 (upper (n:=n) (v:=v) hd) (lower hd) (Complement.error q) := by sorry

theorem middle_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (hn : ∀ i, 2≤f i) :
    Printed (fun j => middle (hn j) (g j) (u j) (l j)) := by sorry

theorem middle_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (middle hn d v q).2.length ≤
      4*Alternating.price n (v+n) q + 210000*Grid.scale n := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end
