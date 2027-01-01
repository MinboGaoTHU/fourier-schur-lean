import FourierSchur.Recursion.MateRoute

-- Recursive Compiler Cut Rotate
section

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
    (rotate hk j).val = if j.val<n-k then k+j.val else j.val-(n-k) := rfl

theorem reverse_index (hk : k≤n) (j : Fin n) (hj : k≤j.val) :
    (rotate hk j.rev).rev.val = j.val-k := by
  rw [Fin.val_rev,index,Fin.val_rev,if_pos (by omega)]
  omega

def priority (k : ℕ) (j : Fin n) := Grid.digit (decide (j.val<k))
def rank (k : ℕ) (j : Fin n) := toLex (priority k j,j)

theorem rank_order (hk : k≤n) : StrictMono ((rank k) ∘ rotate hk) := by
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex.mpr
  have u := index hk i
  have w := index hk j
  unfold priority
  by_cases hi : (rotate hk i).val<k <;> by_cases hj : (rotate hk j).val<k
  · exact Or.inr ⟨by simp [hi,hj],Fin.lt_def.mpr (by change (rotate hk i).val < (rotate hk j).val;split_ifs at u w <;> omega)⟩
  · split_ifs at u w <;> omega
  · exact Or.inl (by simp only [decide_eq_false hi,decide_eq_true hj]; decide)
  · exact Or.inr ⟨by simp [hi,hj],Fin.lt_def.mpr (by change (rotate hk i).val < (rotate hk j).val;split_ifs at u w <;> omega)⟩

theorem unique (hk : k≤n) (σ : Perm n)
    (ho : ∀ j l, j≤l → priority k (σ j) ≤ priority k (σ l))
    (ht : ∀ j l, j≤l → priority k (σ j) = priority k (σ l) → σ j ≤ σ l) :
    σ = rotate hk := by
  apply Equiv.ext
  apply congrFun
  apply Grid.rank_unique _ _ _ (rotate hk).bijective (rank_order hk)
  intro j l h
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (ho _ _ h.le).eq_or_lt with e|e
  · exact Or.inr ⟨e,lt_of_le_of_ne (ht _ _ h.le e) (σ.injective.ne h.ne)⟩
  · exact Or.inl e

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Sort
section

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
    WordBank y (stableBank p n 1 t (pattern c) X) (w ∘ rotate hk) := by
  have a : RecordInputs y (records k w) (pattern c) X := by
    intro j
    have h := Grid.singleton_bit (y:=y) (c j.val)
    rw [hc j] at h
    exact ⟨h,hw j⟩
  obtain ⟨σ,_,t,ho,ht⟩ := stable_output a e
  have eq : σ = rotate hk := unique hk σ ho ht
  subst σ
  exact fun j => (t j).1

def lane (rev : Bool) (n j : ℕ) := if rev then n-1-j else j

theorem lane_ok {j : ℕ} (rev : Bool) (hj : j<n) : lane rev n j < n := by
  unfold lane
  split <;> omega

theorem lane_rev (j : Fin n) : lane true n j.val = j.rev.val := by
  simp [lane,Fin.val_rev]
  omega

theorem positive (hn : 2≤n) : 0<B n :=
  Nat.clog_pos (by decide) (by omega)

theorem joined (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) (hd : 2≤d)
    (j : Fin n) :
    zeroWord hd i.last (Fin.append x z) j =
      if h : j.val < i.l.val then x ⟨j.val,h⟩
      else z ⟨j.val-i.l.val,by have := i.size; omega⟩ := by
  have a : j.val < i.last.val := by change j.val < i.l.val+i.n; have := i.size;omega
  unfold zeroWord
  rw [dif_pos a]
  split
  · exact Fin.append_left x z ⟨j.val,‹_›⟩
  · let l : Fin i.n := ⟨j.val-i.l.val,by have := i.size;omega⟩
    have e : (⟨j.val,a⟩ : Fin i.last.val) = Fin.natAdd i.l.val l := by
      apply Fin.ext
      simp only [l,Fin.val_natAdd]
      omega
    rw [e,Fin.append_right]

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Header
section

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
    W n+2 ≤ Grid.boundary n ∧ Grid.boundary n ≤ W n+Grid.gateCost n := by
  unfold Grid.gateCost Grid.boundary Grid.beginAt Grid.fee
  have e : W n = RectRegisters.W n := rfl
  omega

theorem remap_safe (n d t : ℕ) :
    Accepts (size n d+t) (W n+t) (remap n d) :=
  BinaryMap.wire_safe (fun _ h => h.trans_le (Nat.le_add_right _ _)) t

theorem grid_safe (n d : ℕ) : Live (size n d) (Grid.gateCost n) (grid n d) := by
  intro j hj g
  have h := Grid.circuit_safe n d j hj g
  exact ⟨remap_safe n d _ _ h.1,remap_safe n d _ _ h.2⟩

theorem mask_ready (n d : ℕ) : Accepts (stop n d) n (mask n d) := by
  intro j hj
  exact remap_safe n d _ _ ((Grid.live_ready hj).trans_le (room n d).2)

theorem column_ready (n d : ℕ) (rev : Bool) :
    Available (stop n d) n (B n) (column n d rev) :=
  fun i hi j hj => remap_safe n d _ _ ((Grid.ranges n d rev).1 i hi j hj)

theorem zero_ready (n d : ℕ) : zero n d+2 ≤ stop n d := by
  have a := (room n d).1.trans (room n d).2
  simp only [zero,remap,BinaryMap.wire,lt_self_iff_false,if_false,Nat.sub_self,Nat.add_zero]
  unfold stop
  omega

theorem simulated (n d : ℕ) (e : Runs (size n d) (Grid.gateCost n) (grid n d) y) :
    Runs (W n) (Grid.gateCost n) (Grid.circuit n d) (y ∘ remap n d) := by
  intro j hj
  have he : remap n d (W n+j) = size n d+j := by
    rw [remap,BinaryMap.wire,if_neg (by omega),Nat.add_sub_cancel_left]
  change y (remap n d (W n+j)) = _
  rw [he]
  exact e j hj

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Load
section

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
    View y i := by
  let y' := y ∘ remap n d
  have u : AtBits y' 0 i.copyQ := by
    intro j
    have t := hx j
    simp only [y',Function.comp_apply,remap,BinaryMap.wire,Nat.zero_add,if_pos j.isLt,id_eq]
    simpa only [Nat.zero_add] using t
  have g := simulated n d e
  have a := (concat_run g).1
  have z := firstPair_run (concat_run a).1
  refine ⟨?_,Grid.live_run i u z (concat_run (concat_run a).2).1,
    fun rev j => (Grid.coordinates h hd hv i u g rev j).1⟩
  have e' : remap n d (W n+1) = zero n d + 1 := by
    simp only [zero,remap,BinaryMap.wire,if_neg (by omega : ¬W n+1 < W n),
      lt_self_iff_false,if_false,Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left]
  exact ⟨z.1,by rw [← e'];exact z.2⟩

theorem active_tail (i : Item n d v) (g : View y i) (j : Fin n) :
    y (mask n d (lane true n j.val)) = decide (i.n≤j.val) := by
  rw [lane_rev,g.active]
  have := i.size
  simp only [Fin.val_rev]
  exact decide_eq_decide.mpr (by omega)

theorem first_col (i : Item n d v) (g : View y i) (j : Fin n) (hj : j.val < i.l.val) :
    Encodes y (B n) (column n d false j.val) (i.ms ⟨j.val,hj⟩).val := by
  have t := g.value false j
  simpa only [Grid.sequence,Bool.false_eq_true,if_false,RectWire.order_left i j hj] using t

theorem tail_col (i : Item n d v) (g : View y i) (j : Fin n) (hj : j.val < i.n) :
    Encodes y (B n) (column n d true j.val) (i.us ⟨j.val,hj⟩).val := by
  have t := g.value true j
  simpa only [Grid.sequence,if_true,RectWire.reverseOrder_left i j hj] using t

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Feed
section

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

theorem head_ready (n d : ℕ) : Available (size n d) n (bits d) (headAt n d) :=
  lift_bank (wordAt_before (W n) n (bits d)) (by unfold size digitLength;omega)
theorem tail_ready (n d : ℕ) : Available (size n d) n (bits d) (tailAt n d) :=
  lift_bank (wordAt_before (W n+digitLength n d) n (bits d)) (by rw [size,← Nat.add_assoc])

theorem init (n d : ℕ) (inv : Bool) :
    ReadyRows (stop n d) 1 (bits d) n (pattern (mask n d)) (readAt n d inv) :=
  ⟨fun j hj _ _ => mask_ready n d j hj,fun _ hj =>
    (tail_ready n d _ (lane_ok inv hj)).weaken (Nat.le_add_right _ _)⟩

theorem jobs_safe (n d : ℕ) (inv : Bool) : Live (stop n d) (bill n d) (jobs n d inv) :=
  stable_safe (init n d inv)

theorem shifted_ready (n d : ℕ) (inv : Bool) :
    Available (start n d) n (bits d) (shifted n d inv) :=
  fun _ hj => (stable_ranges (stable_before (init n d inv))).1 _ (lane_ok inv hj)

theorem read_data (hx : AtBits y 0 (frame i₀ x w₀)) :
    AtBits y 0 i₀.copyQ ∧ storesLetters y (headAt n d) x ∧ storesLetters y (tailAt n d) w₀ := by
  obtain ⟨h,u⟩ := at_join.mp hx
  rw [Nat.zero_add] at u
  obtain ⟨a,b⟩ := at_join.mp u
  exact ⟨h,digitLetters_read a,digitLetters_read b⟩

def flipped (inv : Bool) (j : Fin n) := if inv then j.rev else j

theorem sorted (hx : AtBits y 0 (frame i₀ x w₀)) (a : View y i₀)
    (e : Runs (stop n d) (bill n d) (jobs n d inv) y) (j : Fin n) :
    Encodes y (bits d) (shifted n d inv j.val)
      (w₀ (flipped inv (rotate (Nat.le_of_lt_succ i₀.l.isLt) (flipped inv j)))).val := by
  let w := fun j => LabelRank.letter (w₀ (flipped inv j))
  have h : WordBank y (readAt n d inv) w := by
    intro r
    have t := (read_data hx).2.2 (flipped inv r)
    have eq : lane inv n r.val = (flipped inv r).val := by
      cases inv
      · rfl
      · exact lane_rev r
    rw [readAt,eq]
    exact t
  have t := sort_run (Nat.le_of_lt_succ i₀.l.isLt) a.active h e (flipped inv j)
  cases inv
  · exact t
  · rw [shifted,lane_rev]
    exact t

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut View
section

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
    WordBank y (wordAt p (bits d)) (small hk m) := by
  intro j l hl
  have t := hx (finProdFinEquiv (j,⟨l,hl⟩))
  rw [cropped,SchurCode.pack_bit] at t
  change y (p+(l+bits d*j.val)) = _ at t
  rw [Nat.add_comm l,← Nat.add_assoc] at t
  simp only [small,Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and]
  exact t

theorem live_crop (hk : k≤n) (m : Word k d) (hj : j.val<k) :
    (small hk m j).val = (m ⟨j.val,hj⟩).val := by
  rw [small,Fin.val_mk,CosetPad.pad_lt hk m j hj,Nat.mod_eq_of_lt]
  exact (LabelRank.letter (m ⟨j.val,hj⟩)).isLt

def restored (i : Item n d v) (x : Word n d) (hk : k≤n) (m : Word k d) : Bits (size n d) :=
  join i.copyQ (join (data x) (cropped hk m))

theorem recover_data {i : Item n d v} {hk : k≤n} (hx : AtBits y 0 (restored i x hk m)) :
    AtBits y 0 i.copyQ ∧ storesLetters y (headAt n d) x ∧ WordBank y (tailAt n d) (small hk m) := by
  obtain ⟨h,u⟩ := at_join.mp hx
  rw [Nat.zero_add] at u
  obtain ⟨a,b⟩ := at_join.mp u
  exact ⟨h,digitLetters_read a,read_crop b⟩

theorem rotated (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d)
    (j : Fin n) (hj : j.val < i.n) :
    zeroWord hd i.last (Fin.append x z) (rotate (Nat.le_of_lt_succ i.l.isLt) j) =
      z ⟨j.val,hj⟩ := by
  have t := index (Nat.le_of_lt_succ i.l.isLt) j
  have := i.size
  rw [if_pos (by omega)] at t
  rw [joined,dif_neg (by omega)]
  exact congrArg z (Fin.ext (by simp only [t]; omega))

theorem returned (i : Item n d v) (z : Word i.n d) (j : Fin n) (hj : i.l.val ≤ j.val) :
    (small (n:=n) (by have := i.size;omega) z
      (rotate (Nat.le_of_lt_succ i.l.isLt) j.rev).rev).val =
        (z ⟨j.val-i.l.val,by have := i.size;omega⟩).val := by
  have a := reverse_index (Nat.le_of_lt_succ i.l.isLt) j hj
  rw [live_crop _ z (by have := i.size;omega)]
  exact congrArg (fun t => (z t).val) (Fin.ext a)

end FourierSchur.RecursiveCompiler.CutWords

end
end
