import Reference.Recursion.MateRoute

-- Recursive Compiler Cut Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stable partition on the prefix bit rotates by the active length.
Reading both the source and the result backwards inverts that rotation. -/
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
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}

def rotate (hk : k≤n) : Perm n where
  toFun j := ⟨if j.val<n-k then k+j.val else j.val-(n-k),by split <;> omega⟩
  invFun j := ⟨if j.val<k then n-k+j.val else j.val-k,by split <;> omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

theorem index (hk : k≤n) (j : Fin n) :
    (rotate hk j).val = if j.val<n-k then k+j.val else j.val-(n-k) := by sorry

theorem reverse_index (hk : k≤n) (j : Fin n) (hj : k≤j.val) :
    (rotate hk j.rev).rev.val = j.val-k := by sorry

def priority (k : ℕ) (j : Fin n) := Grid.digit (decide (j.val<k))
def rank (k : ℕ) (j : Fin n) := toLex (priority k j,j)

theorem rank_order (hk : k≤n) : StrictMono ((rank k) ∘ rotate hk) := by sorry

theorem unique (hk : k≤n) (σ : Perm n)
    (ho : ∀ j l, j≤l → priority k (σ j) ≤ priority k (σ l))
    (ht : ∀ j l, j≤l → priority k (σ j) = priority k (σ l) → σ j ≤ σ l) :
    σ = rotate hk := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Register-level characterization of the cyclic shift. -/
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
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
variable {c : ℕ → ℕ}

def pattern (c : ℕ → ℕ) : DataBank := fun i _ => c i
def records (k : ℕ) (w : Fin n → RoutingRecord.Word t) : RoutingRecord.Data 1 t n :=
  fun i => (priority k i,w i)

theorem sort_run (hk : k≤n) (hc : ∀ j : Fin n, y (c j.val) = decide (j.val<k))
    {w : Fin n → RoutingRecord.Word t} (hw : WordBank y X w)
    (e : Runs p (stableCost n 1 t) (stableRows p n 1 t (pattern c) X) y) :
    WordBank y (stableBank p n 1 t (pattern c) X) (w ∘ rotate hk) := by sorry

def lane (rev : Bool) (n j : ℕ) := if rev then n-1-j else j

theorem lane_ok {j : ℕ} (rev : Bool) (hj : j<n) : lane rev n j < n := by sorry

theorem lane_rev (j : Fin n) : lane true n j.val = j.rev.val := by sorry

theorem positive (hn : 2≤n) : 0<B n := by sorry

theorem joined (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) (hd : 2≤d)
    (j : Fin n) :
    zeroWord hd i.last (Fin.append x z) j =
      if h : j.val < i.l.val then x ⟨j.val,h⟩
      else z ⟨j.val-i.l.val,by have := i.size; omega⟩ := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluate the grid program on the leading Q register while the
two payload arrays remain in place. -/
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
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}

abbrev size (n d : ℕ) := W n + (digitLength n d + digitLength n d)
abbrev stop (n d : ℕ) := size n d + Grid.gateCost n
def frame (i : Item n d v) (x w : Word n d) : Bits (size n d) :=
  join i.copyQ (join (data x) (data w))
def remap (n d : ℕ) := BinaryMap.wire (W n) (size n d) id
def mask (n d j : ℕ) := remap n d (Grid.liveAt n j)
def column (n d : ℕ) (rev : Bool) (j k : ℕ) := remap n d (Grid.col n d rev j k)
def zero (n d : ℕ) := remap n d (W n)
def grid (n d : ℕ) (j : ℕ) := BinaryMap.wireStep (W n) (size n d) id (Grid.circuit n d j)

theorem room (n d : ℕ) :
    W n+2 ≤ Grid.boundary n ∧ Grid.boundary n ≤ W n+Grid.gateCost n := by sorry

theorem remap_safe (n d t : ℕ) :
    Accepts (size n d+t) (W n+t) (remap n d) := by sorry

theorem grid_safe (n d : ℕ) : Live (size n d) (Grid.gateCost n) (grid n d) := by sorry

theorem mask_ready (n d : ℕ) : Accepts (stop n d) n (mask n d) := by sorry

theorem column_ready (n d : ℕ) (rev : Bool) :
    Available (stop n d) n (B n) (column n d rev) := by sorry

theorem zero_ready (n d : ℕ) : zero n d+2 ≤ stop n d := by sorry

theorem simulated (n d : ℕ) (e : Runs (size n d) (Grid.gateCost n) (grid n d) y) :
    Runs (W n) (Grid.gateCost n) (Grid.circuit n d) (y ∘ remap n d) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Length mask, constants, and actual column addresses from the
untouched Q packet, even when its active support is empty. -/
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
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}

structure View (y : ℕ → Bool) (i : Item n d v) : Prop where
  fixed : FixedPair y (zero n d)
  active : ∀ j : Fin n, y (mask n d j.val) = decide (j.val < i.l.val)
  value : ∀ (rev : Bool) (j : Fin n),
    Encodes y (B n) (column n d rev j.val) (Grid.sequence rev i j).1.val

theorem view (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (size n d) (Grid.gateCost n) (grid n d) y) :
    View y i := by sorry

theorem active_tail (i : Item n d v) (g : View y i) (j : Fin n) :
    y (mask n d (lane true n j.val)) = decide (i.n≤j.val) := by sorry

theorem first_col (i : Item n d v) (g : View y i) (j : Fin n) (hj : j.val < i.l.val) :
    Encodes y (B n) (column n d false j.val) (i.ms ⟨j.val,hj⟩).val := by sorry

theorem tail_col (i : Item n d v) (g : View y i) (j : Fin n) (hj : j.val < i.n) :
    Encodes y (B n) (column n d true j.val) (i.us ⟨j.val,hj⟩).val := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Feed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The second payload is sorted once. Reversing both sets of
addresses realizes the inverse with exactly the same price. -/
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
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
variable {i₀ : Item n d v} {x w₀ : Word n d} {inv : Bool}

def headAt (n d : ℕ) := wordAt (W n) (bits d)
def tailAt (n d : ℕ) := wordAt (W n+digitLength n d) (bits d)
def readAt (n d : ℕ) (inv : Bool) (j : ℕ) := tailAt n d (lane inv n j)
abbrev bill (n d : ℕ) := stableCost n 1 (bits d)
abbrev start (n d : ℕ) := stop n d + bill n d
def jobs (n d : ℕ) (inv : Bool) :=
  stableRows (stop n d) n 1 (bits d) (pattern (mask n d)) (readAt n d inv)
def bank (n d : ℕ) (inv : Bool) :=
  stableBank (stop n d) n 1 (bits d) (pattern (mask n d)) (readAt n d inv)
def shifted (n d : ℕ) (inv : Bool) (j : ℕ) := bank n d inv (lane inv n j)

theorem head_ready (n d : ℕ) : Available (size n d) n (bits d) (headAt n d) := by sorry

theorem tail_ready (n d : ℕ) : Available (size n d) n (bits d) (tailAt n d) := by sorry

theorem init (n d : ℕ) (inv : Bool) :
    ReadyRows (stop n d) 1 (bits d) n (pattern (mask n d)) (readAt n d inv) := by sorry

theorem jobs_safe (n d : ℕ) (inv : Bool) : Live (stop n d) (bill n d) (jobs n d inv) := by sorry

theorem shifted_ready (n d : ℕ) (inv : Bool) :
    Available (start n d) n (bits d) (shifted n d inv) := by sorry

theorem read_data (hx : AtBits y 0 (frame i₀ x w₀)) :
    AtBits y 0 i₀.copyQ ∧ storesLetters y (headAt n d) x ∧ storesLetters y (tailAt n d) w₀ := by sorry

def flipped (inv : Bool) (j : Fin n) := if inv then j.rev else j

theorem sorted (hx : AtBits y 0 (frame i₀ x w₀)) (a : View y i₀)
    (e : Runs (stop n d) (bill n d) (jobs n d inv) y) (j : Fin n) :
    Encodes y (bits d) (shifted n d inv j.val)
      (w₀ (flipped inv (rotate (Nat.le_of_lt_succ i₀.l.isLt) (flipped inv j)))).val := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut View
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Projection of the padded second array to the actual alphabet
width. Inactive low bits need not encode legal letters. -/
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
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open CosetPad (pad)
variable {x : Word n d} {m : Word k d} {j : Fin n}

def cropped (hk : k≤n) (m : Word k d) : Bits (digitLength n d) :=
  SchurCode.pack (fun i => fun j => (pad hk m i).val.testBit j.val)
def small (hk : k≤n) (m : Word k d) (i : Fin n) : RoutingRecord.Word (bits d) :=
  ⟨(pad hk m i).val % 2^bits d,Nat.mod_lt _ (by positivity)⟩

theorem read_crop {hk : k≤n} (hx : AtBits y p (cropped hk m)) :
    WordBank y (wordAt p (bits d)) (small hk m) := by sorry

theorem live_crop (hk : k≤n) (m : Word k d) (hj : j.val<k) :
    (small hk m j).val = (m ⟨j.val,hj⟩).val := by sorry

def restored (i : Item n d v) (x : Word n d) (hk : k≤n) (m : Word k d) : Bits (size n d) :=
  join i.copyQ (join (data x) (cropped hk m))

theorem recover_data {i : Item n d v} {hk : k≤n} (hx : AtBits y 0 (restored i x hk m)) :
    AtBits y 0 i.copyQ ∧ storesLetters y (headAt n d) x ∧ WordBank y (tailAt n d) (small hk m) := by sorry

theorem rotated (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d)
    (j : Fin n) (hj : j.val < i.n) :
    zeroWord hd i.last (Fin.append x z) (rotate (Nat.le_of_lt_succ i.l.isLt) j) =
      z ⟨j.val,hj⟩ := by sorry

theorem returned (i : Item n d v) (z : Word i.n d) (j : Fin n) (hj : i.l.val ≤ j.val) :
    (small (n:=n) (by have := i.size;omega) z
      (rotate (Nat.le_of_lt_succ i.l.isLt) j.rev).rev).val =
        (z ⟨j.val-i.l.val,by have := i.size;omega⟩).val := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end
