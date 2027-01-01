import Reference.Uniformity.BranchLevelProduct

-- Small Uniform Chronology Branch Sign TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform printability of the complete signed threshold comparator -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

variable {a₀ : ℕ → ℕ}

theorem entryCount_fast (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => entryCount (e q) (g q) (h q)) := by sorry

theorem entryFlag_fast (hl : Fast l) (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => entryFlag (l q) (e q) (g q) (h q)) := by sorry

theorem coherentRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hh : Fast h) (ha : Fast a₀) (hd : SpanTable D) (ht : TableBits T) :
    TableRows (fun q => coherentRows (l q) (f q) (e q) (g q) (h q) (a₀ q) (D q) (T q)) := by sorry

def scanConstant :=
  (exprCap eCut+10) + ((exprCap ePickTop+10) + ((exprCap ePickMid+10) +
    ((exprCap eBad+10) + exprCap modeExpr)))

theorem eUnit_cost {α : Type} (p : WordExpr α) (w : ℕ) (h : m≤d+2) :
    eUnit w p*m ≤ (exprCap p+10)*((w+1)^2*(d+2)) := by sorry

theorem cost_join {a b i j n : ℕ} (ha : a≤ i*n) (hb : b≤j*n) : a+b≤(i+j)*n := by sorry

theorem modeScan_cost (w d : ℕ) :
    modeScanFee w d ≤ scanConstant*((w+1)^2*(d+2)) := by sorry

def entryConstant := scanConstant + (4*judgeConst+4)

theorem entry_cost (hw : 0<w) (d p : ℕ) :
    entryCount w d p ≤ entryConstant*((d+2)*(w+2*p+3))^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Deck
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Concrete layout of the two GT controls and the row, threshold and sign registers -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

def upperWidth (d w : ℕ) := (d+3)*w
def controlWidth (d w : ℕ) := upperWidth d w + upperWidth d w
def deckWidth (d w a p : ℕ) := controlWidth d w + (a + (a + (p+1)))
def deckTop (d w : ℕ) (B : ℕ → ℕ) : Bits (upperWidth d w) :=
  code (Packed.mk (fun r : Fin (d+3) => BitVec.ofNat w (B r.val)))
def deckKey (d w : ℕ) (B C : ℕ → ℕ) := join (deckTop d w B) (deckTop d w C)
def deckWord (d w : ℕ) (B C : ℕ → ℕ) (j i : BitVec a) (t : BitVec p) (c : Bool) :
    Bits (deckWidth d w a p) :=
  join (deckKey d w B C) (join (code j) (join (code i) (join (code t) (fun _ : Fin 1 => c))))

def deckField (d w a p r : ℕ) : SpanArg → ℕ → ℕ
  | .dim => fixedWord (deckWidth d w a p) d
  | .index => fixedWord (deckWidth d w a p) r
  | .row => zeroHigh (deckWidth d w a p) a (fun i => controlWidth d w + a + i)
  | .col => zeroHigh (deckWidth d w a p) a (fun i => controlWidth d w + i)
  | .top => wordAt 0 w r
  | .next => wordAt 0 w (r+1)
  | .mid => wordAt (upperWidth d w) w r
def deckT (d w a : ℕ) (i : ℕ) := controlWidth d w + a + a + i
def deckF (d w a p : ℕ) := deckT d w a p

theorem deck_ready (d w a p : ℕ) :
    SpanReady (deckWidth d w a p+2) w d (deckField d w a p) := by sorry

theorem deckT_ready (d w a p : ℕ) : Accepts (deckWidth d w a p+2) p (deckT d w a) := by sorry

theorem deckF_ready (d w a p : ℕ) : deckF d w a p < deckWidth d w a p+2 := by sorry

theorem deckTop_store (h : AtBits v z (deckTop d w B)) (hr : r<d+3) :
    Stores v (wordAt z w r) (BitVec.ofNat w (B r)) := by sorry

theorem deckWord_store (h : AtBits v 0 (deckWord d w B C j₀ i₀ t₁ coin))
    (hz : FixedPair v (deckWidth d w a p)) (ha : a≤w) :
    SpanRead v w d (deckField d w a p) B C i₀.toNat j₀.toNat ∧
      Stores v (deckT d w a) (BitVec.ofNat p t₁.toNat) ∧ v (deckF d w a p)=coin := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Deck Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two clean output bits for phase kickback with explicit bit generation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

def deckMap (d a p : ℕ) (hw : 3<w) : BinaryMap (deckWidth d w a p) 2 where
  count := 2 + entryCount w d p
  rows := concatAt 2 firstPair
    (coherentRows (deckWidth d w a p+2) (deckWidth d w a p) w d p (deckF d w a p)
      (deckField d w a p) (deckT d w a))
  out := fun _ => entryFlag (deckWidth d w a p+2) w d p
  pos := by decide
  safe := concat_safe (firstPair_safe _) (entry_safe le_rfl hw (deck_ready _ _ _ _)
    (deckT_ready _ _ _ _) (deckF_ready _ _ _ _))
  ready := fun _ _ => by rw [← Nat.add_assoc];exact entry_before _ _ _ _

theorem deckMap_run (hw : 3<6*b) (ha : a≤6*b) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C i₀.toNat j₀.toNat) :
    ComputesBits (deckMap d a p hw) (deckWord d (6*b) B C j₀ i₀ t₁ coin)
      (fun _ => slotBit d B C i₀.toNat j₀.toNat (2^p) t₁.toNat coin) := by sorry

variable {a' b'₀ d' p' : ℕ → ℕ}

theorem upperWidth_fast (hd : Fast d') (he : Fast e) :
    Fast (fun q => upperWidth (d' q) (e q)) := by sorry

theorem controlWidth_fast (hd : Fast d') (he : Fast e) :
    Fast (fun q => controlWidth (d' q) (e q)) := by sorry

theorem deckWidth_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => deckWidth (d' q) (e q) (a' q) (p' q)) := by sorry

theorem deckField_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    SpanTable (fun q => deckField (d' q) (e q) (a' q) (p' q)) := by sorry

theorem deckRows_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p')
    (hw : ∀ q, 3<e q) :
    TableRows (fun q => (deckMap (d' q) (a' q) (p' q) (hw q)).rows) := by sorry

theorem deckMap_print (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p')
    (hw : ∀ q, 3<e q) :
    BinaryPrinted (fun q => deckMap (d' q) (a' q) (p' q) (hw q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Kick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean, uniformly generated binary phase kickback -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

variable {L : ℕ → ℕ} {G : ∀ q, BinaryMap (L q) 2}

abbrev kickRoom (F : BinaryMap n 2) := n+(2+(F.count+3))

theorem kick_fit (F : BinaryMap n 2) : n+2+F.count+3 ≤ kickRoom F := by sorry

def kickLeft (F : BinaryMap n 2) : Fin (kickRoom F) :=
  right n _ (left 2 (F.count+3) 0)

def kickRight (F : BinaryMap n 2) : Fin (kickRoom F) :=
  right n _ (left 2 (F.count+3) 1)

theorem kick_ne (F : BinaryMap n 2) : kickLeft F ≠ kickRight F := by sorry

def kick (F : BinaryMap n 2) : Circuit (kickRoom F) :=
  let c := mapEmit F (kick_fit F)
  c ++ [pairedSign (kickLeft F) (kickRight F) (kick_ne F)] ++ dagger c

theorem kick_cost (F : BinaryMap n 2) : (kick F).length ≤ 24*F.count+5 := by sorry

theorem kick_run {F : BinaryMap n 2} {x : Bits n} {b : Bool}
    (hf : ComputesBits F x (fun _ => b)) :
    run (kick F) (ket (join x (zeros (2+(F.count+3))))) =
      (boolPhase b:ℂ) • ket (join x (zeros (2+(F.count+3)))) := by sorry

theorem kickRoom_fast (hl : Fast L) (hg : BinaryPrinted G) :
    Fast (fun q => kickRoom (G q)) := by sorry

theorem kick_print (hl : Fast L) (hg : BinaryPrinted G) :
    Uniform parameters (fun q => kickRoom (G q)) (fun q => kick (G q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A coherent uniform sample of both an address and its signed dyadic ordinate -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

def drawScale (m : ℕ) := ((Real.sqrt 2:ℂ)^m)⁻¹

theorem drawScale_sq (m : ℕ) : star (drawScale m) * drawScale m = ((2:ℂ)^m)⁻¹ := by sorry

abbrev DrawPoint (a p : ℕ) := Fin (2^a) × Fin (2^p) × Bool
abbrev drawWidth (a p : ℕ) := a+(p+1)

def drawCode (a p : ℕ) : DrawPoint a p ≃ Bits (drawWidth a p) :=
  Equiv.ofBijective (fun z => code (BitVec.ofFin z.1,BitVec.ofFin z.2.1,z.2.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨i,t,c⟩ ⟨j,u,d⟩ h
      have he := BitCircuit.Encoding.inj h
      exact congrArg (fun z : BitVec a × BitVec p × Bool => (z.1.toFin,z.2.1.toFin,z.2.2)) he,
      by simp [DrawPoint,Bits,drawWidth,Nat.pow_add]⟩)

theorem drawCode_value (i : BitVec a) (t : BitVec p) (coin : Bool) :
    drawCode a p (i.toFin,t.toFin,coin) =
      join (code i) (join (code t) (fun _ : Fin 1 => coin)) := by sorry

def draw (n a p : ℕ) := carry n (carry a (BinaryQFT.transform (drawWidth a p)))

theorem draw_cost (n a p : ℕ) :
    (draw n a p).length ≤ (drawWidth a p)^2+drawWidth a p := by sorry

theorem drawWidth_fast (ha : Fast a') (hp : Fast p') :
    Fast (fun q => drawWidth (a' q) (p' q)) := by sorry

theorem draw_print (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Uniform parameters (fun q => n' q + (a' q + drawWidth (a' q) (p' q)))
      (fun q => draw (n' q) (a' q) (p' q)) := by sorry

theorem draw_slot (x : Bits n) (y : Bits m) :
    slot (turn (flat n m)) x (ket y) = ket (join x y) := by sorry

theorem draw_run (x : Bits n) (j : BitVec a) (p : ℕ) :
    run (draw n a p) (ket (join x (join (code j) (zeros (drawWidth a p))))) =
      drawScale (drawWidth a p) • ∑ z : DrawPoint a p,
        ket (join x (join (code j) (drawCode a p z))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Mirror
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform physical exchange of the two channel registers with arbitrary threshold bits -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

abbrev sampleWidth (n a p : ℕ) := n+(a+drawWidth a p)

def mirrorTaps (n a : ℕ) := joinAt n id
  (joinAt a (fun i => n+a+i) (joinAt a (fun i => n+i) (fun i => n+a+a+i)))

theorem mirror_safe (n a p : ℕ) :
    Accepts (sampleWidth n a p+2) (sampleWidth n a p) (mirrorTaps n a) := by sorry

theorem mirror_rule (v : Bits n) (x y : Bits a) (z : Bits (p+1)) :
    (tapRule (mirror_safe n a p)).Maps (join v (join x (join y z)))
      (join v (join y (join x z))) := by sorry

theorem mirror_fast (hn : Fast n') (ha : Fast a') :
    TableBits (fun q => mirrorTaps (n' q) (a' q)) := by sorry

theorem sampleWidth_pos (n a p : ℕ) : 0 < sampleWidth n a p := by sorry

theorem sampleWidth_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => sampleWidth (n' q) (a' q) (p' q)) := by sorry

abbrev mirrorBound (n a p N : ℕ) := sampleWidth n a p + sampleWidth n a p + 2 < N

def mirrorPair (h : mirrorBound n a p N) : Circuit N :=
  wireBridge (tapRule (mirror_safe n a p)) (tapRule (mirror_safe n a p))
    (sampleWidth_pos n a p) (sampleWidth_pos n a p) h

theorem mirrorPair_run (h : mirrorBound n a p N)
    (v : Bits n) (x y : Bits a) (z : Bits (p+1)) :
    run (mirrorPair h) (basisPad N (join v (join x (join y z)))) =
      basisPad N (join v (join y (join x z))) := by sorry

theorem mirrorPair_fee (h : mirrorBound n a p N) :
    (mirrorPair h).length ≤ 24*2 + sampleWidth n a p + 2*sampleWidth n a p := by sorry

theorem mirrorPair_print (hn : Fast n') (ha : Fast a') (hp : Fast p') (hN : Fast N')
    (h : ∀ q, mirrorBound (n' q) (a' q) (p' q) (N' q)) :
    Uniform parameters N' (fun q => mirrorPair (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Phase Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Phase response on arbitrary control words and its exact reduction on bounded GT rows -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

theorem rowAgreement {v w : ℕ → Bool} {r : Step} (hr : permitted n r)
    (hv : ∀ i<n, v i = w i) : valueAt v r = valueAt w r := by sorry

noncomputable def sampleTape (x : Bits n) (r : ℕ → Step) : ℕ → ℕ → Bool
  | 0 => observe x
  | k+1 => fun i => if i = n+k then valueAt (sampleTape x r k) (r k)
      else sampleTape x r k i

theorem sampleTape_run (x : Bits n) {r : ℕ → Step} (h : Live n m r) :
    AtBits (sampleTape x r m) 0 x ∧ Runs n m r (sampleTape x r m) := by sorry

theorem sampleTape_eq (x : Bits n) {r : ℕ → Step} (h : Live n m r)
    (hx : AtBits v 0 x) (hr : Runs n m r v) :
    ∀ i<n+m, v i = sampleTape x r m i := by sorry

def phaseWord (hw : 3<w) (x : Bits (deckWidth d w a p)) : Bool :=
  let F := deckMap d a p hw
  sampleTape x F.rows F.count (F.out 0)

theorem phaseWord_result (hw : 3<w) (x : Bits (deckWidth d w a p)) :
    ComputesBits (deckMap d a p hw) x (fun _ => phaseWord hw x) := by sorry

theorem phaseWord_exact (hw : 3<6*b) (ha : a≤6*b) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C i₀.toNat j₀.toNat) :
    phaseWord hw (deckWord d (6*b) B C j₀ i₀ t₁ coin) =
      slotBit d B C i₀.toNat j₀.toNat (2^p) t₁.toNat coin := by sorry

theorem phaseWord_run (hw : 3<w) (x : Bits (deckWidth d w a p))
    (h : kickRoom (deckMap d a p hw) ≤ N) :
    run (widen h (kick (deckMap d a p hw))) (basisPad N x) =
      (boolPhase (phaseWord hw x):ℂ) • basisPad N x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical transition from a channel to the phase-weighted sum of all tested channels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

def sampleTag (N : ℕ) (v : Bits n) (j : Fin (2^a)) := basisPad N (join v (code (BitVec.ofFin j)))

def sampleBits (v : Bits n) (j i : Fin (2^a)) (t : Fin (2^p)) (coin : Bool) :
    Bits (sampleWidth n a p) :=
  join v (join (code (BitVec.ofFin j)) (drawCode a p (i,t,coin)))

theorem sampleBits_eq (v : Bits n) (j i : Fin (2^a)) (t : Fin (2^p)) (coin : Bool) :
    sampleBits v j i t coin = join v (join (code (BitVec.ofFin j))
      (join (code (BitVec.ofFin i)) (join (code (BitVec.ofFin t)) (fun _ : Fin 1 => coin)))) := by sorry

theorem draw_pad_run (h : sampleWidth n a p ≤ N) (v : Bits n) (j : Fin (2^a)) :
    run (widen h (draw n a p)) (sampleTag N v j) =
      drawScale (drawWidth a p) • ∑ i : Fin (2^a), ∑ t : Fin (2^p), ∑ coin : Bool,
        basisPad N (sampleBits v j i t coin) := by sorry

def sampleWeight (hw : 3<w) (v : Bits (controlWidth d w)) (j i : Fin (2^a))
    (t : Fin (2^p)) (coin : Bool) : ℂ :=
  boolPhase (phaseWord (d:=d) (a:=a) (p:=p) hw (sampleBits v j i t coin))

variable {hw : 3<w}

def signedMirror (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :=
  widen hu (kick (deckMap d a p hw)) ++ mirrorPair hm

theorem signedMirror_run (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    run (signedMirror hu hm) (basisPad N (sampleBits v₀ j₁ i₁ s₁ coin)) =
      sampleWeight hw v₀ j₁ i₁ s₁ coin • basisPad N (sampleBits v₀ i₁ j₁ s₁ coin) := by sorry

theorem draw_room (hm : mirrorBound n a p N) : sampleWidth n a p ≤ N := by sorry

def sampled (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :=
  let c := widen (draw_room hm) (draw (controlWidth d w) a p)
  c ++ signedMirror hu hm ++ dagger c

theorem sampled_state (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    run (widen (draw_room hm) (draw (controlWidth d w) a p))
        (run (sampled hu hm) (sampleTag N v₀ j₁)) =
      drawScale (drawWidth a p) • ∑ i : Fin (2^a), ∑ t : Fin (2^p), ∑ coin : Bool,
        sampleWeight hw v₀ j₁ i t coin • basisPad N (sampleBits v₀ i j₁ t coin) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sampling Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Orthogonality between all control sectors and exact zero-work entries of the physical sampler -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

theorem basisPad_delta (h : n≤N) (x y : Bits n) :
    ⟪basisPad N x,basisPad N y⟫_ℂ = if x=y then 1 else 0 := by sorry

theorem codeFin_inj (a : ℕ) : Function.Injective (fun i : Fin (2^a) => code (BitVec.ofFin i)) := by sorry

theorem sampleBits_inj (v u : Bits n) (j i l r : Fin (2^a)) (t s : Fin (2^p)) (x y : Bool) :
    sampleBits v j i t x = sampleBits u l r s y ↔
      v=u ∧ j=l ∧ i=r ∧ t=s ∧ x=y := by sorry

theorem draw_pad_inner (h : sampleWidth n a p ≤ N) (v u : Bits n) (j i l : Fin (2^a))
    (s : Fin (2^p)) (coin : Bool) :
    ⟪run (widen h (draw n a p)) (sampleTag N v j),basisPad N (sampleBits u l i s coin)⟫_ℂ =
      if v=u ∧ j=l then star (drawScale (drawWidth a p)) else 0 := by sorry

variable {hw : 3<w}

theorem sampled_entry (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    ⟪sampleTag N v₁ i₁,run (sampled hu hm) (sampleTag N v₀ j₁)⟫_ℂ =
      if v₁=v₀ then ((2:ℂ)^drawWidth a p)⁻¹ *
        ∑ t : Fin (2^p), ∑ coin : Bool, sampleWeight hw v₀ j₁ i₁ t coin else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Attenuate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Calibrating the exact amplification angle for a power-of-two pair of channels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

theorem drawPower_fast (ha : Small a') : Fast (fun q => 2^a' q) := by sorry

theorem drawDigits (a : ℕ) : SmallCycleControl.bits (2^a - 1) = a := by sorry

theorem attenuate_print (ha : Small a') :
    Uniform parameters (fun q => a' q + 1) (fun q => [tilt (a' q)]) := by sorry

theorem pairedRounds (a : ℕ) : rounds (2*a) = 2^a := by sorry

theorem pairedAmplitude (a : ℕ) :
    amplitude (2*a) = sin (angle (2^a)) * 2^a := by sorry

theorem attenuate_entry (m : ℕ) :
    run [tilt m] (ket (zeros (m+1))) (zeros (m+1)) = (amplitude m:ℂ) := by sorry

theorem carried_entry (c : Circuit m) (y : Bits n) (x : Space n) :
    ⟪clean n m (ket y),run (carry n c) (clean n m x)⟫_ℂ =
      run c (ket (zeros m)) (zeros m) * ⟪ket y,x⟫_ℂ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Calibrated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The calibrated reduced Clebsch–Gordan sampler, including every off-control entry -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

theorem basisPad_grow (h : n≤N) (x : Bits n) (t : ℕ) :
    basisPad (N+t) x = clean N t (basisPad N x) := by sorry

variable {hw : 3<w}

def calibrated (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) : Circuit (N+(2*a+1)) :=
  widen (Nat.le_add_right _ _) (sampled hu hm) ++ carry N [tilt (2*a)]

theorem calibrated_entry (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    ⟪sampleTag (N+(2*a+1)) v₁ i₁,
      run (calibrated hu hm) (sampleTag (N+(2*a+1)) v₀ j₁)⟫_ℂ =
      if v₁=v₀ then (sin (angle (2^a)):ℂ) *
        (∑ t : Fin (2^p), ∑ coin : Bool, sampleWeight hw v₀ j₁ i₁ t coin) / ((2:ℂ)^p * 2)
        else 0 := by sorry

def slotMean (d : ℕ) (B C : ℕ → ℕ) (i j p : ℕ) : ℝ :=
  (∑ t : Fin (2^p), slotValue d B C i j (2^p) t.val) / 2^p

def calibratedKey (d w : ℕ) (B C : ℕ → ℕ) : Bits (controlWidth d w) := deckKey d w B C

theorem sampleWeight_eq (hw : 3<6*b) (ha : a≤6*b) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C i₁.val j₁.val) (t : Fin (2^p)) (coin : Bool) :
    sampleWeight hw (calibratedKey d (6*b) B C) j₁ i₁ t coin =
      (boolPhase (slotBit d B C i₁.val j₁.val (2^p) t.val coin):ℂ) := by sorry

theorem calibrated_diagonal {hw : 3<6*b} (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d (6*b)) a p N)
    (ha : a≤6*b) (hb : 4*K+2<2^b) (hf : SpanFit K d B C i₁.val j₁.val) :
    let v := calibratedKey d (6*b) B C
    ⟪sampleTag (N+(2*a+1)) v i₁,run (calibrated hu hm) (sampleTag (N+(2*a+1)) v j₁)⟫_ℂ =
      (sin (angle (2^a)):ℂ) * (slotMean d B C i₁.val j₁.val p:ℂ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact clean-work reflections about the full, possibly invalid, channel domain -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

def vacancy (n N : ℕ) := clear (tail n N)
abbrev vacuumWork (n N : ℕ) := 3+(trailing n N+1)
def vacuumTest (h : n<N) : Circuit (N+(1+vacuumWork n N)) :=
  conjunction (trail_eq h).le (trail_eq h).le le_rfl le_rfl
    (blankTest (trailing n N)) (blankTest (trailing n N))

theorem vacuum_sets (h : n<N) : Sets (vacancy n N) (vacuumTest h) := by sorry

theorem vacuum_fee (h : n<N) : (vacuumTest h).length ≤ 28*N + 11 := by sorry

theorem vacuumWork_fast (hn : Fast n') (hN : Fast N') :
    Fast (fun q => vacuumWork (n' q) (N' q)) := by sorry

theorem vacuum_print (hn : Fast n') (hN : Fast N') (h : ∀ q, n' q<N' q) :
    Uniform parameters (fun q => N' q+(1+vacuumWork (n' q) (N' q)))
      (fun q => vacuumTest (h q)) := by sorry

theorem sampleLabel_bijective (n a : ℕ) : Function.Bijective
    (fun z : Bits n × Fin (2^a) => join z.1 (code (BitVec.ofFin z.2))) := by sorry

theorem vacancy_sample (v : Bits n) (j : Fin (2^a)) :
    vacancy (n+a) N (Reach.zeroFill N (join v (code (BitVec.ofFin j)))) = true := by sorry

theorem sample_vacancy (h : n+a≤N) (x : Bits N) (hx : vacancy (n+a) N x = true) :
    ∃ v : Bits n, ∃ j : Fin (2^a), x = Reach.zeroFill N (join v (code (BitVec.ofFin j))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single Definition 2.1 generator for the complete calibrated amplitude-amplification circuit -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

def sampleRoom (d w a p : ℕ) :=
  deckWidth d w a p + (2+(2+entryCount w d p+3)) + deckWidth d w a p
def signalRoom (d w a p : ℕ) := sampleRoom d w a p + (2*a+1)
def tagWidth (d w a : ℕ) := controlWidth d w + a
def channelRoom (d w a p : ℕ) :=
  signalRoom d w a p + (1+vacuumWork (tagWidth d w a) (signalRoom d w a p))

theorem sampleKickBound (d a p : ℕ) (hw : 3<w) :
    kickRoom (deckMap d a p hw) ≤ sampleRoom d w a p := by sorry

theorem sampleMirrorBound (d w a p : ℕ) :
    mirrorBound (controlWidth d w) a p (sampleRoom d w a p) := by sorry

theorem sampleTagBound (d w a p : ℕ) : tagWidth d w a < signalRoom d w a p := by sorry

theorem channelTagBound (d w a p : ℕ) : tagWidth d w a ≤ channelRoom d w a p := by sorry

def signalCircuit (d a p : ℕ) (hw : 3<w) : Circuit (signalRoom d w a p) :=
  calibrated (sampleKickBound d a p hw) (sampleMirrorBound _ _ _ _)

def channelCircuit (d a p : ℕ) (hw : 3<w) : Circuit (channelRoom d w a p) :=
  let t := vacuumTest (sampleTagBound d w a p)
  boost (signalCircuit d a p hw) t t (2^a)

theorem sampleRoom_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => sampleRoom (d' q) (e q) (a' q) (p' q)) := by sorry

theorem signalRoom_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => signalRoom (d' q) (e q) (a' q) (p' q)) := by sorry

theorem tagWidth_fast (hd : Fast d') (he : Fast e) (ha : Fast a') :
    Fast (fun q => tagWidth (d' q) (e q) (a' q)) := by sorry

theorem channelRoom_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => channelRoom (d' q) (e q) (a' q) (p' q)) := by sorry

theorem signalCircuit_print (hd : Fast d') (he : Fast e) (ha : Small a') (hp : Fast p')
    (hw' : ∀ q, 3<e q) :
    Uniform parameters (fun q => signalRoom (d' q) (e q) (a' q) (p' q))
      (fun q => signalCircuit (d' q) (a' q) (p' q) (hw' q)) := by sorry

theorem channelCircuit_print (hd : Fast d') (he : Fast e) (ha : Small a') (hp : Fast p')
    (hw' : ∀ q, 3<e q) :
    Uniform parameters (fun q => channelRoom (d' q) (e q) (a' q) (p' q))
      (fun q => channelCircuit (d' q) (a' q) (p' q) (hw' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Machine Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quadratic arithmetic cost per amplified call, with explicit gates and live qubits -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

def channelUnit (d w p : ℕ) := ((d+2)*(w+2*p+3))^2
def channelConstant := 300*(entryConstant+40)

theorem channelUnit_bounds (d p : ℕ) (ha : a≤w) :
    1 ≤ channelUnit d w p ∧ a ≤ channelUnit d w p ∧
      (drawWidth a p)^2 + drawWidth a p ≤ 2*channelUnit d w p ∧
      deckWidth d w a p ≤ 6*channelUnit d w p := by sorry

theorem signalRoom_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    signalRoom d w a p ≤ (entryConstant+40)*channelUnit d w p := by sorry

theorem signalCircuit_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    (signalCircuit d a p hw).length ≤ (24*entryConstant+180)*channelUnit d w p := by sorry

theorem channelRoom_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    channelRoom d w a p ≤ channelConstant*channelUnit d w p := by sorry

theorem channelCircuit_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    (channelCircuit d a p hw).length ≤ channelConstant*2^a*channelUnit d w p := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stability for a single column with a larger clean flag space than the valid image -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

structure PointWalk (U S D : UnitaryOn n) (z r : Space n) (p : ℕ) (δ : ℝ) : Prop where
  neg : S r = -r
  pos : D z = z
  mark : ‖S (U z) - (U z - (2*(sin (GridAmplification.angle p):ℂ)) • r)‖ ≤ 2*δ
  reflect : ‖D (U.symm r) - ((2*(sin (GridAmplification.angle p):ℂ)) • z - U.symm r)‖ ≤ 2*δ

variable {U S D : UnitaryOn n} {z r : Space n} {δ : ℝ}
theorem PointWalk.evolve (h : PointWalk U S D z r p δ) (a : ℝ) :
    let θ := GridAmplification.angle p
    ‖SmallAmplify.step U S D ((cos a:ℂ) • U z + (sin (a-θ):ℂ) • r) -
      ((cos (a+θ+θ):ℂ) • U z + (sin (a+θ):ℂ) • r)‖ ≤ 4*δ := by sorry

theorem PointWalk.iterate (h : PointWalk U S D z r p δ) (k : ℕ) :
    let θ := GridAmplification.angle p
    ‖(cos θ:ℂ) • (SmallAmplify.step U S D)^[k] (U z) -
      ((cos ((2*k+1)*θ):ℂ) • U z + (sin ((2*k+1)*θ-θ):ℂ) • r)‖ ≤
      4*k*δ := by sorry

theorem PointWalk.amplify (h : PointWalk U S D z r p δ) (hp : 1 ≤ p) :
    ‖(SmallAmplify.step U S D)^[p] (U z) - r‖ ≤ 8*p*δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Compressed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compression onto the clean work subspace and implementation of its two reflections -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

def tagProject (k N : ℕ) : Space N →ₗ[ℂ] Space N :=
  (2:ℂ)⁻¹ • (LinearMap.id - (SmallReflection.phase (vacancy k N) true).toLinearEquiv.toLinearMap)

theorem tagProject_apply (k : ℕ) (v : Space N) (x : Bits N) :
    tagProject k N v x = if vacancy k N x then v x else 0 := by sorry

theorem tagProject_mark (k : ℕ) (v : Space N) :
    SmallReflection.phase (vacancy k N) true v = v - (2:ℂ) • tagProject k N v := by sorry

theorem tagProject_reflect (k : ℕ) (v : Space N) :
    SmallReflection.phase (vacancy k N) false v = (2:ℂ) • tagProject k N v - v := by sorry

theorem sampleTag_apply (v : Bits n) (j : Fin (2^a)) (x : Bits N) :
    sampleTag N v j x = if x=Reach.zeroFill N (join v (code (BitVec.ofFin j))) then 1 else 0 := by sorry

theorem sampleTag_inner (v : Bits n) (j : Fin (2^a)) (z : Space N) :
    ⟪sampleTag N v j,z⟫_ℂ = z (Reach.zeroFill N (join v (code (BitVec.ofFin j)))) := by sorry

theorem sampleTag_delta (h : n+a≤N) (v u : Bits n) (j i : Fin (2^a)) :
    ⟪sampleTag N v j,sampleTag N u i⟫_ℂ = if v=u ∧ j=i then 1 else 0 := by sorry

theorem sampleTag_norm (v : Bits n) (j : Fin (2^a)) : ‖sampleTag N v j‖ = 1 := by sorry

theorem tagProject_fixed (v : Bits n) (j : Fin (2^a)) :
    tagProject (n+a) N (sampleTag N v j) = sampleTag N v j := by sorry

theorem tagProject_expansion (h : n+a≤N) (v : Bits n) (z : Space N)
    (f : Fin (2^a) → ℂ)
    (he : ∀ u : Bits n, ∀ i : Fin (2^a), ⟪sampleTag N u i,z⟫_ℂ = if u=v then f i else 0) :
    tagProject (n+a) N z = ∑ i, f i • sampleTag N v i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Point Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Projection-error form of the two reflection estimates -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

theorem tagProject_walk {U : UnitaryOn N} {z y : Space N} {δ : ℝ}
    (hz : tagProject k N z=z) (hy : tagProject k N y=y)
    (he : ‖tagProject k N (U z) - (sin (GridAmplification.angle t):ℂ) • y‖ ≤ δ)
    (hf : ‖tagProject k N (U.symm y) - (sin (GridAmplification.angle t):ℂ) • z‖ ≤ δ) :
    PointWalk U (SmallReflection.phase (vacancy k N) true)
      (SmallReflection.phase (vacancy k N) false) z y t δ := by sorry

theorem packedChoice_le (j : Option (Fin d)) : packedChoice j ≤ d := by sorry

theorem packedChoice_injective (d : ℕ) : Function.Injective (@packedChoice d) := by sorry

theorem packedChoice_exists (hj : J≤d) : ∃ j : Option (Fin d), packedChoice j = J := by sorry

def sourceIndex (hcap : d<2^a) (j : ValidIn d B C) : Fin (2^a) :=
  ⟨packedChoice j.val,(packedChoice_le _).trans_lt hcap⟩

def targetIndex (hcap : d<2^a) (i : ValidOut d B C) : Fin (2^a) :=
  ⟨i.val.val,(Nat.le_of_lt_succ i.val.isLt).trans_lt hcap⟩

theorem sourceIndex_inj (hcap : d<2^a) : Function.Injective (sourceIndex (B:=B) (C:=C) hcap) := by sorry

theorem targetIndex_inj (hcap : d<2^a) : Function.Injective (targetIndex (B:=B) (C:=C) hcap) := by sorry

theorem sourceCard (hcap : d<2^a) (B C : ℕ → ℕ) :
    Fintype.card (ValidIn d B C) ≤ 2^a := by sorry

theorem targetCard (hcap : d<2^a) (B C : ℕ → ℕ) :
    Fintype.card (ValidOut d B C) ≤ 2^a := by sorry

theorem slotMean_valid (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : ValidOut d B C) (j : ValidIn d B C) (p : ℕ) :
    |slotMean d B C i.val.val (packedChoice j.val) p - reduceBlock d B C i j| ≤
      ((2:ℝ)^p)⁻¹ := by sorry

theorem slotMean_support (hb : rowShape B (d+1)) (hc : rowShape C d)
    (hcap : d<2^a) (p : ℕ) (i j : Fin (2^a))
    (h : slotMean d B C i.val j.val p ≠ 0) :
    i ∈ Set.range (targetIndex (B:=B) (C:=C) hcap) ∧
    j ∈ Set.range (sourceIndex (B:=B) (C:=C) hcap) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact compressed action of the forward and adjoint samplers on the promised control sector -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

structure ChannelContext (d a b K : ℕ) (B C : ℕ → ℕ) : Prop where
  width : 3<6*b
  address : a≤6*b
  digits : 4*K+2<2^b
  size : d<2^a
  slack : 2^a≤K
  top : ∀ r, B r≤K
  mid : ∀ r, C r≤K
  high : rowShape B (d+1)
  low : rowShape C d

abbrev channelSine (a : ℕ) : ℂ := sin (GridAmplification.angle (2^a))

namespace ChannelContext
variable (h : ChannelContext d a b K B C)

theorem fit (h : ChannelContext d a b K B C) (i j : Fin (2^a)) : SpanFit K d B C i.val j.val := by sorry

def key (_h : ChannelContext d a b K B C) := calibratedKey d (6*b) B C
def column (N : ℕ) (j : ValidIn d B C) := sampleTag N h.key (sourceIndex h.size j)
def row (N : ℕ) (i : ValidOut d B C) := sampleTag N h.key (targetIndex h.size i)
def signal (p : ℕ) := run (signalCircuit d a p h.width)
def grade (p : ℕ) := tagProject (controlWidth d (6*b)+a) (signalRoom d (6*b) a p)

theorem entry (p : ℕ) (i j : Fin (2^a)) (v : Bits (controlWidth d (6*b))) :
    ⟪sampleTag (signalRoom d (6*b) a p) v i,h.signal p (sampleTag _ h.key j)⟫_ℂ =
      if v=h.key then channelSine a * (slotMean d B C i.val j.val p:ℂ) else 0 := by sorry

theorem adjointEntry (p : ℕ) (i j : Fin (2^a)) (v : Bits (controlWidth d (6*b))) :
    ⟪sampleTag (signalRoom d (6*b) a p) v j,(h.signal p).symm (sampleTag _ h.key i)⟫_ℂ =
      if v=h.key then channelSine a * (slotMean d B C i.val j.val p:ℂ) else 0 := by sorry

theorem forward (p : ℕ) (j : ValidIn d B C) :
    grade (d:=d) (b:=b) (a:=a) p (h.signal p (h.column _ j)) =
      ∑ i : ValidOut d B C, (channelSine a *
        (slotMean d B C i.val.val (packedChoice j.val) p:ℂ)) • h.row _ i := by sorry

theorem reverseSignal (p : ℕ) (i : ValidOut d B C) :
    grade (d:=d) (b:=b) (a:=a) p ((h.signal p).symm (h.row _ i)) =
      ∑ j : ValidIn d B C, (channelSine a *
        (slotMean d B C i.val.val (packedChoice j.val) p:ℂ)) • h.column _ j := by sorry

end ChannelContext

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Signal Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Forward and adjoint operator errors on individual promised channels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

theorem channelSine_bound (a : ℕ) : ‖channelSine a‖ ≤ 1 := by sorry

theorem finiteError {δ : ℝ} (hd : 0≤δ) (hα : Fintype.card α≤2^a)
    (z : α → Space N) (hz : ∀ i, ‖z i‖ ≤ δ) :
    ‖∑ i, z i‖ ≤ (2:ℝ)^a * δ := by sorry

theorem meanError (hα : Fintype.card α≤2^a) (x : α → Space N) (hx : ∀ i, ‖x i‖ = 1)
    (f g : α → ℝ) (he : ∀ i, |f i-g i| ≤ ((2:ℝ)^p)⁻¹) :
    ‖(∑ i, (channelSine a * (f i:ℂ)) • x i) -
      channelSine a • ∑ i, (g i:ℂ) • x i‖ ≤ (2:ℝ)^a * ((2:ℝ)^p)⁻¹ := by sorry

namespace ChannelContext
variable (ctx : ChannelContext d a b K B C)

def goalVector (N : ℕ) (j : ValidIn d B C) :=
  ∑ i : ValidOut d B C, (reduceBlock d B C i j:ℂ) • ctx.row N i

def backVector (N : ℕ) (i : ValidOut d B C) :=
  ∑ j : ValidIn d B C, (reduceBlock d B C i j:ℂ) • ctx.column N j

theorem forwardError (p : ℕ) (j : ValidIn d B C) :
    ‖grade (d:=d) (b:=b) (a:=a) p (ctx.signal p (ctx.column _ j)) -
      channelSine a • ctx.goalVector _ j‖ ≤ (2:ℝ)^a * ((2:ℝ)^p)⁻¹ := by sorry

theorem reverseError (p : ℕ) (i : ValidOut d B C) :
    ‖grade (d:=d) (b:=b) (a:=a) p ((ctx.signal p).symm (ctx.row _ i)) -
      channelSine a • ctx.backVector _ i‖ ≤ (2:ℝ)^a * ((2:ℝ)^p)⁻¹ := by sorry

theorem retrace (N : ℕ) (j : ValidIn d B C) :
    ∑ i : ValidOut d B C, (reduceBlock d B C i j:ℂ) • ctx.backVector N i = ctx.column N j := by sorry

theorem returnError (p : ℕ) (j : ValidIn d B C) :
    ‖grade (d:=d) (b:=b) (a:=a) p ((ctx.signal p).symm (ctx.goalVector _ j)) -
      channelSine a • ctx.column _ j‖ ≤ (2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^p)⁻¹) := by sorry

end ChannelContext

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Amplified
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fully amplified physical channel, including explicit workspace and dyadic error -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

theorem projection_boost {z y : Space N} (h : k<N) (U : Circuit N) (ht : 1≤t)
    (hz : tagProject k N z=z) (hy : tagProject k N y=y)
    (he : ‖tagProject k N (run U z) - (sin (GridAmplification.angle t):ℂ) • y‖ ≤ δ)
    (hf : ‖tagProject k N ((run U).symm y) - (sin (GridAmplification.angle t):ℂ) • z‖ ≤ δ) :
    ‖run (boost U (vacuumTest h) (vacuumTest h) t) (clean N (1+vacuumWork k N) z) -
      clean N (1+vacuumWork k N) y‖ ≤ 8*t*δ := by sorry

def channelError (a p : ℕ) : ℝ := 8*(2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^p)⁻¹))

theorem channelError_positive (a p : ℕ) : 0<channelError a p := by sorry

namespace ChannelContext
variable (ctx : ChannelContext d a b K B C)

theorem column_extend (hs : controlWidth d (6*b) + a ≤ N) (t : ℕ)
    (j : ValidIn d B C) : ctx.column (N+t) j = clean N t (ctx.column N j) := by sorry

theorem goal_extend (hs : controlWidth d (6*b) + a ≤ N) (t : ℕ)
    (j : ValidIn d B C) : ctx.goalVector (N+t) j = clean N t (ctx.goalVector N j) := by sorry

theorem amplified (p : ℕ) (j : ValidIn d B C) :
    ‖run (channelCircuit d a p ctx.width) (ctx.column _ j) - ctx.goalVector _ j‖ ≤
      channelError a p := by sorry

theorem amplified_linear (p : ℕ) (f : ValidIn d B C → ℂ) (R : ℝ) (hR : 0≤R)
    (hf : ∀ j, ‖f j‖ ≤ R) :
    ‖run (channelCircuit d a p ctx.width) (∑ j, f j • ctx.column _ j) -
      ∑ j, f j • ctx.goalVector _ j‖ ≤ (2:ℝ)^a * (R * channelError a p) := by sorry

end ChannelContext

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Parameters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Choosing log-size arithmetic and precision for all levels of a bounded alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

def channelDigits (n D : ℕ) := bits n + bits D + 4
def channelPrecision (D t : ℕ) := t + 4*bits D + 3

theorem digitsFit (n D : ℕ) : 4*(n+2^bits D)+2 < 2^channelDigits n D := by sorry

theorem channelWidth_ok (n D : ℕ) : 3<6*channelDigits n D := by sorry

theorem channelCap_ok (n D : ℕ) : bits D ≤ 6*channelDigits n D := by sorry

theorem plannedContext (hd : d≤D₀) (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (ht : rowShape B (d+1)) (hm : rowShape C d) :
    ChannelContext d (bits D₀) (channelDigits n D₀) (n+2^bits D₀) B C := by sorry

theorem plannedError (D t : ℕ) :
    (2:ℝ)^bits D * channelError (bits D) (channelPrecision D t) = ((2:ℝ)^t)⁻¹ := by sorry

abbrev plannedWidth (n D d t : ℕ) :=
  channelRoom d (6*channelDigits n D) (bits D) (channelPrecision D t)
def plannedCircuit (n D d t : ℕ) : Circuit (plannedWidth n D d t) :=
  channelCircuit d (bits D) (channelPrecision D t) (channelWidth_ok n D)

theorem plannedWidth_fast (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Fast (fun q => plannedWidth (n' q) (e q) (d' q) (p' q)) := by sorry

theorem plannedCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => plannedWidth (n' q) (e q) (d' q) (p' q))
      (fun q => plannedCircuit (n' q) (e q) (d' q) (p' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Planned
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform physical BCH rotation with the advertised cubic gate and quadratic space dependence -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

def plannedScale (n D t : ℕ) := bits n + bits D + t + 1
def plannedConstant := 29*2*channelConstant*40^2

theorem channelUnit_plan (n D d t : ℕ) :
    channelUnit d (6*channelDigits n D) (channelPrecision D t) ≤
      (d+2)^2 * (40*plannedScale n D t)^2 := by sorry

theorem plannedWidth_bound (n D d t : ℕ) :
    plannedWidth n D d t ≤ plannedConstant*(d+2)^2*(plannedScale n D t)^2 := by sorry

theorem plannedCircuit_bound (n D d t : ℕ) :
    29*(plannedCircuit n D d t).length ≤
      plannedConstant*(D+1)*(d+2)^2*(plannedScale n D t)^2 := by sorry

def plannedTag (n D d t : ℕ) (B C : ℕ → ℕ) (j : ℕ) :=
  sampleTag (plannedWidth n D d t) (calibratedKey d (6*channelDigits n D) B C)
    (BitVec.ofNat (bits D) j).toFin

theorem plannedTag_eq (n D d t : ℕ) (B C : ℕ → ℕ) (j : Fin (2^bits D)) :
    plannedTag n D d t B C j.val =
      sampleTag (plannedWidth n D d t) (calibratedKey d (6*channelDigits n D) B C) j := by sorry

theorem planned_action (hd : d≤D₀) (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (ht : rowShape B (d+1)) (hm : rowShape C d) (t : ℕ)
    (f : ValidIn d B C → ℂ) (R : ℝ) (hR : 0≤R) (hf : ∀ j, ‖f j‖≤R) :
    ‖run (plannedCircuit n D₀ d t)
      (∑ j, f j • plannedTag n D₀ d t B C (packedChoice j.val)) -
      ∑ j, f j • ∑ i : ValidOut d B C,
        (reduceBlock d B C i j:ℂ) • plannedTag n D₀ d t B C i.val.val‖ ≤
      ((2:ℝ)^t)⁻¹ * R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Parked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact coherent bypass for letters above the current BCH level -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

theorem quiet_kick (F : BinaryMap n 2) : quiet (kick F) := by sorry

theorem quiet_draw (n a p : ℕ) : quiet (draw n a p) := by sorry

theorem quiet_signedMirror (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) : quiet (signedMirror hu hm) := by sorry

theorem quiet_signalCircuit (d a p : ℕ) (hw : 3<w) : quiet (signalCircuit d a p hw) := by sorry

theorem quiet_vacuum (h : n<N) : quiet (vacuumTest h) := by sorry

theorem quiet_channelCircuit (d a p : ℕ) (hw : 3<w) : quiet (channelCircuit d a p hw) := by sorry

def guardedCircuit (n D d t : ℕ) := parkCircuit (plannedCircuit n D d t)

theorem guardedCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => plannedWidth (n' q) (e q) (d' q) (p' q)+3)
      (fun q => guardedCircuit (n' q) (e q) (d' q) (p' q)) := by sorry

theorem guardedCircuit_bound (n D d t : ℕ) :
    (guardedCircuit n D d t).length ≤
      plannedConstant*(D+1)*(d+2)^2*(plannedScale n D t)^2 := by sorry

theorem guardedCircuit_run (n D d t : ℕ) (s : Bool) (v : Space (plannedWidth n D d t)) :
    run (guardedCircuit n D d t) (skipSlot _ s v) =
      skipSlot _ s (if s then v else run (plannedCircuit n D d t) v) := by sorry

theorem guarded_action (hd : d≤D₀) (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (ht : rowShape B (d+1)) (hm : rowShape C d) (t : ℕ)
    (f : ValidIn d B C → ℂ) (R : ℝ) (hR : 0≤R) (hf : ∀ j, ‖f j‖≤R) :
    ‖run (guardedCircuit n D₀ d t)
      (∑ j, f j • skipSlot _ false (plannedTag n D₀ d t B C (packedChoice j.val))) -
      ∑ j, f j • ∑ i : ValidOut d B C,
        (reduceBlock d B C i j:ℂ) • skipSlot _ false (plannedTag n D₀ d t B C i.val.val)‖ ≤
      ((2:ℝ)^t)⁻¹ * R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Logical Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Connecting physical addresses to the actual intermediate and result GT labels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

def midChoice (c : BranchMid μ d) : ValidIn d (lengths μ) (c.path d) :=
  Classical.choose (validIn_exists (chain_shape c.chain d) c.source)

theorem midChoice_spec (c : BranchMid μ d) :
    sourceOf (c.path d) (midChoice c).val = c.lower := by sorry

theorem midChoice_path (μ : Shape k) (hc : RowChain X₀ d)
    (j : ValidIn d (lengths μ) (X₀ d)) : midChoice (midPath μ hc j) = j := by sorry

theorem midShape (c : BranchMid μ d) : rowShape (lengths μ) (d+1) := by sorry

theorem outRows (r : LetterResults μ (d+1)) :
    upperTarget d (lengths μ) (gtRows r.2 d) (lengths r.1.val) := by sorry

def outChoice (r : LetterResults μ (d+1)) : ValidOut d (lengths μ) (gtRows r.2 d) :=
  Classical.choose (validOut_exists (outRows r))

theorem outChoice_spec (r : LetterResults μ (d+1)) :
    incRow (lengths μ) (outChoice r).val.val = lengths r.1.val := by sorry

theorem outChoice_path (μ : Shape k) (hc : RowChain X₀ d)
    (i : ValidOut d (lengths μ) (X₀ d)) :
    (outChoice (outPath μ hc i)).val = i.val := by sorry

def midTag (n D t : ℕ) (c : BranchMid μ d) :=
  plannedTag n D d t (lengths μ) (c.path d) (packedChoice (midChoice c).val)
def outTag (n D t : ℕ) (r : LetterResults μ (d+1)) :=
  plannedTag n D d t (lengths μ) (gtRows r.2 d) (outChoice r).val.val

theorem midTag_path (n D t : ℕ) (μ : Shape k) (hc : RowChain X₀ d)
    (j : ValidIn d (lengths μ) (X₀ d)) :
    midTag n D t (midPath μ hc j) =
      plannedTag n D d t (lengths μ) (X₀ d) (packedChoice j.val) := by sorry

theorem outTag_path (n D t : ℕ) (μ : Shape k) (hc : RowChain X₀ d)
    (i : ValidOut d (lengths μ) (X₀ d)) :
    outTag n D t (outPath μ hc i) = plannedTag n D d t (lengths μ) (X₀ d) i.val.val := by sorry

def afterVector (f : BranchMid μ d → ℂ) (r : LetterResults μ (d+1)) : ℂ :=
  ∑ c, (afterMatrix μ d r c:ℂ) * f c

theorem afterVector_path (μ : Shape k) (hc : RowChain X₀ d) (f : BranchMid μ d → ℂ)
    (i : ValidOut d (lengths μ) (X₀ d)) :
    afterVector f (outPath μ hc i) =
      ∑ j, (reduceBlock d (lengths μ) (X₀ d) i j:ℂ) * f (midPath μ hc j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Combining arbitrarily many coherent control sectors without a dimension penalty -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

def sectorNorm (label : α → Bits m) (f : α → ℂ) (u : Bits m) :=
  Real.sqrt (∑ x, if u=label x then ‖f x‖^2 else 0)

theorem sectorNorm_nonneg (label : α → Bits m) (f : α → ℂ) (u : Bits m) :
    0 ≤ sectorNorm label f u := by sorry

theorem sectorNorm_bound (f : α → ℂ) {x : α} {u : Bits m} (hx : u=label x) :
    ‖f x‖ ≤ sectorNorm label f u := by sorry

theorem sectorNorm_sq (label : α → Bits m) (f : α → ℂ) (u : Bits m) :
    sectorNorm label f u ^ 2 = ∑ x, if u=label x then ‖f x‖^2 else 0 := by sorry

theorem sectorNorm_sum (label : α → Bits m) (f : α → ℂ) :
    ∑ u, sectorNorm label f u ^ 2 = ∑ x, ‖f x‖^2 := by sorry

def sectorData (label : α → Bits m) (x : α → Space N) (f : α → ℂ) (u : Bits m) :=
  ∑ i, if u=label i then f i • x i else 0

def combinedData (label : α → Bits m) (x : α → Space N) (f : α → ℂ) :=
  ∑ i, f i • slot (turn (flat m N)) (label i) (x i)

theorem combinedData_split (label : α → Bits m) (x : α → Space N) (f : α → ℂ) (u : Bits m) :
    split (turn (flat m N)) (combinedData label x f) u = sectorData label x f u := by sorry

theorem sector_combine (c : Circuit N) (label : α → Bits m) (outLabel : β → Bits m)
    (x : α → Space N) (y : β → Space N) (f : α → ℂ) (g : β → ℂ)
    (hd : 0≤δ) (he : ∀ u, ‖run c (sectorData label x f u) - sectorData outLabel y g u‖ ≤
      δ * sectorNorm label f u) :
    ‖run (carry m c) (combinedData label x f) - combinedData outLabel y g‖ ≤
      δ * Real.sqrt (∑ i, ‖f i‖^2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch After Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical action of the BCH sampler on every path sector of the true branching matrix -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

structure SeparatesPaths (inMark : BranchMid μ d → Bits m)
    (outMark : LetterResults μ (d+1) → Bits m) : Prop where
  input : ∀ c z, inMark c=inMark z ↔ c.path=z.path
  output : ∀ c r, inMark c=outMark r ↔ c.path=cutRows (gtRows r.2) d

theorem mid_sector (h : SeparatesPaths inMark outMark) (c : BranchMid μ d)
    (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    sectorData inMark (midTag n D t) f (inMark c) =
      ∑ j : ValidIn d (lengths μ) (c.path d),
        f (midPath μ c.chain j) • plannedTag n D d t (lengths μ) (c.path d) (packedChoice j.val) := by sorry

theorem out_sector (h : SeparatesPaths inMark outMark) (c : BranchMid μ d)
    (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    sectorData outMark (outTag n D t) (afterVector f) (inMark c) =
      ∑ j : ValidIn d (lengths μ) (c.path d), f (midPath μ c.chain j) •
        ∑ i : ValidOut d (lengths μ) (c.path d), (reduceBlock d (lengths μ) (c.path d) i j:ℂ) •
          plannedTag n D d t (lengths μ) (c.path d) i.val.val := by sorry

theorem empty_sector (h : SeparatesPaths inMark outMark) (f : BranchMid μ d → ℂ)
    {v : Bits m} (hv : v ∉ Set.range inMark)
    (x : BranchMid μ d → Space N) (y : LetterResults μ (d+1) → Space N) :
    sectorData inMark x f v = 0 ∧ sectorData outMark y (afterVector f) v = 0 := by sorry

theorem afterSector_action (h : SeparatesPaths inMark outMark) (hn : k+1≤n) (hd : d≤D₀)
    (t : ℕ) (f : BranchMid μ d → ℂ) (u : Bits m) :
    ‖run (plannedCircuit n D₀ d t) (sectorData inMark (midTag n D₀ t) f u) -
      sectorData outMark (outTag n D₀ t) (afterVector f) u‖ ≤
      ((2:ℝ)^t)⁻¹ * sectorNorm inMark f u := by sorry

theorem afterGlobal_action (h : SeparatesPaths inMark outMark) (hn : k+1≤n) (hd : d≤D₀)
    (t : ℕ) (f : BranchMid μ d → ℂ) :
    ‖run (carry m (plannedCircuit n D₀ d t)) (combinedData inMark (midTag n D₀ t) f) -
      combinedData outMark (outTag n D₀ t) (afterVector f)‖ ≤
      ((2:ℝ)^t)⁻¹ * Real.sqrt (∑ c, ‖f c‖^2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Path Storage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An explicit binary encoding for all lower levels carried intact through the rotation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

def bandBits (n D : ℕ) := 6 * channelDigits n D
def bandSize (n D : ℕ) := (D+3)*bandBits n D
def levelsSize (n D d : ℕ) := d*bandSize n D
def bandWord (n D : ℕ) (B : ℕ → ℕ) : Packed (D+3) (BitVec (bandBits n D)) :=
  ⟨fun r => BitVec.ofNat _ (B r.val)⟩

def lowerLevels (n D d : ℕ) (X : ℕ → ℕ → ℕ) : Bits (levelsSize n D d) :=
  code (Packed.mk (fun l : Fin d => bandWord n D (X (l.val+1))))

theorem bandCapacity (n D : ℕ) : n < 2^bandBits n D := by sorry

theorem bandWord_injective (hd : d≤D₀) (hB : rowShape B d) (hC : rowShape C d)
    (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (h : bandWord n D₀ B = bandWord n D₀ C) : B=C := by sorry

theorem lowerLevels_eq (hd : d≤D₀) (hx : RowChain X₀ d) (hy : RowChain Y₀ d)
    (hX : ∀ r, X₀ d r ≤ n) (hY : ∀ r, Y₀ d r ≤ n) :
    lowerLevels n D₀ d X₀ = lowerLevels n D₀ d Y₀ ↔ X₀=Y₀ := by sorry

def midLevels (n D : ℕ) (c : BranchMid μ d) := lowerLevels n D d c.path
def outLevels (n D : ℕ) (r : LetterResults μ (d+1)) :=
  lowerLevels n D d (cutRows (gtRows r.2) d)

theorem lowerLevels_separate (hn : k+1≤n) (hd : d≤D₀) (μ : Shape k) :
    SeparatesPaths (midLevels (μ:=μ) (d:=d) n D₀) (outLevels n D₀) := by sorry

theorem bandBits_fast (hn : Fast n') (hD : Fast e) :
    Fast (fun q => bandBits (n' q) (e q)) := by sorry

theorem bandSize_fast (hn : Fast n') (hD : Fast e) :
    Fast (fun q => bandSize (n' q) (e q)) := by sorry

theorem levelsSize_fast (hn : Fast n') (hD : Fast e) (hd : Fast d') :
    Fast (fun q => levelsSize (n' q) (e q) (d' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Basis Storage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both physical basis encodings at a BCH level are injective and carry unit amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

abbrev rotationSpan (n D d t : ℕ) := levelsSize n D d + plannedWidth n D d t

def registerPattern (n D d t : ℕ) (B C : ℕ → ℕ) (j : ℕ) :=
  Reach.zeroFill (plannedWidth n D d t)
    (join (calibratedKey d (6*channelDigits n D) B C) (code (BitVec.ofNat (bits D) j)))

def midPattern (n D t : ℕ) (c : BranchMid μ d) : Bits (rotationSpan n D d t) :=
  join (midLevels n D c) (registerPattern n D d t (lengths μ) (c.path d) (packedChoice (midChoice c).val))

def outPattern (n D t : ℕ) (r : LetterResults μ (d+1)) : Bits (rotationSpan n D d t) :=
  join (outLevels n D r) (registerPattern n D d t (lengths μ) (gtRows r.2 d) (outChoice r).val.val)

theorem fill_inj (h : n≤N) : Function.Injective (@Reach.zeroFill n N) := by sorry

theorem registerPattern_read {B' C' : ℕ → ℕ} (hd : d≤D₀) (hi : I≤d) (hj : J≤d)
    (he : registerPattern n D₀ d t B C I = registerPattern n D₀ d t B' C' J) : I=J := by sorry

theorem midPattern_inj (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (μ : Shape k) :
    Function.Injective (midPattern (μ:=μ) (d:=d) n D₀ t) := by sorry

theorem outPattern_inj (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (μ : Shape k) :
    Function.Injective (outPattern (μ:=μ) (d:=d) n D₀ t) := by sorry

theorem midPattern_state (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    combinedData (midLevels n D) (midTag n D t) f =
      ∑ c, f c • ket (midPattern n D t c) := by sorry

theorem outPattern_state (n D t : ℕ) (f : LetterResults μ (d+1) → ℂ) :
    combinedData (outLevels n D) (outTag n D t) f =
      ∑ r, f r • ket (outPattern n D t r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch One Level
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniformly generated physical implementation of the entire afterMatrix, with coherent control -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

def rotationCircuit (n D d t : ℕ) :=
  carry (levelsSize n D d) (plannedCircuit n D d t)
def levelCircuit (n D d t : ℕ) := parkCircuit (rotationCircuit n D d t)

theorem rotationSpan_fast (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Fast (fun q => rotationSpan (n' q) (e q) (d' q) (p' q)) := by sorry

theorem rotationCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => rotationSpan (n' q) (e q) (d' q) (p' q))
      (fun q => rotationCircuit (n' q) (e q) (d' q) (p' q)) := by sorry

theorem levelCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => rotationSpan (n' q) (e q) (d' q) (p' q)+3)
      (fun q => levelCircuit (n' q) (e q) (d' q) (p' q)) := by sorry

theorem levelCircuit_cost (n D d t : ℕ) :
    (levelCircuit n D d t).length ≤ plannedConstant*(D+1)*(d+2)^2*(plannedScale n D t)^2 := by sorry

theorem levelCircuit_physical (n D d t : ℕ) (b : Bool) (v : Space (rotationSpan n D d t)) :
    run (levelCircuit n D d t) (skipSlot _ b v) =
      skipSlot _ b (if b then v else run (rotationCircuit n D d t) v) := by sorry

theorem rotation_action (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (f : BranchMid μ d → ℂ) :
    ‖run (rotationCircuit n D₀ d t) (∑ c, f c • ket (midPattern n D₀ t c)) -
      ∑ r, afterVector f r • ket (outPattern n D₀ t r)‖ ≤
      ((2:ℝ)^t)⁻¹ * ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (BranchMid μ d))‖ := by sorry

theorem levelCircuit_action (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (f : BranchMid μ d → ℂ) :
    ‖run (levelCircuit n D₀ d t)
        (skipSlot _ false (∑ c, f c • ket (midPattern n D₀ t c))) -
      skipSlot _ false (∑ r, afterVector f r • ket (outPattern n D₀ t r))‖ ≤
      ((2:ℝ)^t)⁻¹ * ‖∑ c, f c • ket (midPattern n D₀ t c)‖ := by sorry

def levelRequestWidth (q : ℕ) :=
  rotationSpan q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2 + 3

def levelRequest (q : ℕ) : Circuit (levelRequestWidth q) :=
  levelCircuit q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem levelRequest_uniform : Uniform parameters levelRequestWidth levelRequest := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch One Level Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit width and gate polynomials for the family of controlled BCH levels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

def levelConstant := plannedConstant+27

theorem level_width (n D d t : ℕ) (hd : d≤D) :
    rotationSpan n D d t + 3 ≤ levelConstant*(D+3)^2*(plannedScale n D t)^2 := by sorry

theorem level_gates (n D d t : ℕ) (hd : d≤D) :
    (levelCircuit n D d t).length ≤ levelConstant*(D+3)^3*(plannedScale n D t)^2 := by sorry

theorem controlled_level (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (μ : Shape k) :
    Function.Injective (midPattern (μ:=μ) (d:=d) n D₀ t) ∧
    Function.Injective (outPattern (μ:=μ) (d:=d) n D₀ t) ∧
    (∀ v, run (levelCircuit n D₀ d t) (skipSlot _ true v) = skipSlot _ true v) ∧
    ∀ f : BranchMid μ d → ℂ, ‖run (levelCircuit n D₀ d t)
        (skipSlot _ false (∑ c, f c • ket (midPattern n D₀ t c))) -
      skipSlot _ false (∑ r, afterVector f r • ket (outPattern n D₀ t r))‖ ≤
      ((2:ℝ)^t)⁻¹ * ‖∑ c, f c • ket (midPattern n D₀ t c)‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Stage Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dense GT words shared by the level transition, letter recursion and final label conversion -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

abbrev channelBand (D : ℕ) (j : ℕ) : Bits (bits D) := BitCircuit.code (A:=BitVec (bits D)) (BitVec.ofNat (bits D) j)
abbrev rackWidth (n D d : ℕ) := levelsSize n D d + bits D

def rackWord (n D d : ℕ) (X : ℕ → ℕ → ℕ) (j : ℕ) : Bits (rackWidth n D d) :=
  join (lowerLevels n D d X) (channelBand D j)

def updateBand (d : ℕ) (j : ℕ) (B : ℕ → ℕ) :=
  if j≤d then incRow B j else B

abbrev stageSpan (n D d t : ℕ) := bandSize n D + (rotationSpan n D d t + 3)

def stageRecord (n D d t : ℕ) (B : ℕ → ℕ) (X : ℕ → ℕ → ℕ) (j : ℕ) :
    Bits (stageSpan n D d t) :=
  join (code (bandWord n D B)) (join
    (join (lowerLevels n D d X) (registerPattern n D d t B (X d) j))
    (skipper (decide (d<j))))

abbrev denseSpan (n D : ℕ) := levelsSize n D D + n*bits D
def denseLabel {n D : ℕ} (l : Tableaux.SchurLabel n D) : Bits (denseSpan n D) :=
  join (lowerLevels n D D (gtRows l.2.1))
    (SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An uncompressed GT grid on the original alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

/-- Keeping the original symbols as levels lets the grid sweeps retain empty levels. -/
def denseLayout (J : Tableau n D) : LabelConversion.Layout n D where
  row i := ⟨(raw J i).1.1.val,
    (Tableaux.row_le_letter J.2 (SchurCode.rowMajor J.1 i)).trans_lt (symbols J i).isLt⟩
  level := symbols J
  sorted := by
    intro i j hij
    apply LabelConversion.slot_le.mpr
    have h := (SchurCode.rowMajor_order J.1).monotone hij
    rcases Prod.Lex.le_iff.mp h with h|⟨hr,hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨Fin.ext (congrArg (fun x : Fin n => x.val) hr),J.2.property.1
        (show SchurCode.rowMajor J.1 i ≤ SchurCode.rowMajor J.1 j from ⟨hr.le,hc⟩)⟩

theorem denseLayout_column (J : Tableau n D) (i : Fin n) :
    (denseLayout J).column i = (raw J i).1.2.val := by sorry

theorem denseLayout_length (J : Tableau n D) (r k : Fin D) :
    (denseLayout J).length r k = gtRows J.2 (k.val+1) r.val := by sorry

theorem denseLayout_grid (J : Tableau n D) (r k : Fin D) :
    ((denseLayout J).grid (slot r k)).val = gtRows J.2 (k.val+1) r.val := by sorry

theorem denseLayout_bound (J : Tableau n D) (r k : Fin D) :
    gtRows J.2 (k.val+1) r.val < 2^bits n := by sorry

theorem denseLayout_tail (J : Tableau n D) (k : Fin D) (hr : D≤r) :
    gtRows J.2 (k.val+1) r = 0 := by sorry

theorem denseVec_read {P : ℕ → ℕ} (a : ℕ) :
    Reads v P (code (BitVec.ofNat w a)) ↔ Encodes v w P a := by sorry

theorem denseBand_width (n D : ℕ) : bits n ≤ bandBits n D := by sorry

theorem denseBits_mono (hD : D≤n) : bits D ≤ bits n := by sorry

theorem denseSymbol_width (hD : D≤n) : SmallValid.bits D ≤ bits n := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reading and writing the transposed, zero-extended GT bands -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

def denseRawPorts (n D : ℕ) :=
  highBank (compactCellsSize n D) (SmallValid.bits D) (symbolPorts n D)

theorem denseRawPorts_ready (n D : ℕ) : CellBanksReady (compactCellsSize n D+2) n
    (rowPorts n D) (colPorts n D) (denseRawPorts n D) := by sorry

theorem denseRawPorts_read (hd : D≤n) (hx : AtBits v 0 (code (cellInput J)))
    (hz : FixedPair v (compactCellsSize n D)) :
    CellBanks v (denseLayout J) (rowPorts n D) (colPorts n D) (denseRawPorts n D) := by sorry

theorem denseReturn_read (hd : D≤n) (h : CellBanks v (denseLayout J) X Y A) :
    Reads v (returnCells n D X Y A) (code (cellInput J)) := by sorry

def denseGridInput (n D j : ℕ) :=
  wordAt (0+bandSize n D*(j%D)) (bandBits n D) (j/D)

theorem denseGridInput_safe (n D : ℕ) :
    Available (levelsSize n D D) (D*D) (bits n) (denseGridInput n D) := by sorry

theorem denseGridInput_read (h : AtBits v 0 (lowerLevels n D D (gtRows J.2))) :
    WordBank v (denseGridInput n D) (denseLayout J).grid := by sorry

def denseGTWord (z n D : ℕ) (A : DataBank) (k r : ℕ) :=
  if r<D then zeroHigh z (bits n) (A (k+D*r)) else fixedWord z 0

def denseGridOutput (z n D : ℕ) (A : DataBank) :=
  interleave (bandSize n D) (fun k => interleave (bandBits n D) (denseGTWord z n D A k))

theorem denseGridOutput_ready (hz : z+2≤N) (ha : Available N (D*D) (bits n) A) :
    Accepts N (levelsSize n D D) (denseGridOutput z n D A) := by sorry

theorem denseGridOutput_read (hz : FixedPair v z) (ha : WordBank v A (denseLayout J).grid) :
    Reads v (denseGridOutput z n D A) (lowerLevels n D D (gtRows J.2)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean conversion between dense GT bands and compact cell records -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

theorem denseLevels_pos (hn : 2≤n) (hd : 2≤D) : 0<levelsSize n D D := by sorry

def denseLoadBank (n D : ℕ) :=
  loadGTBank (compactCellsSize n D+2) n D (rowPorts n D) (denseRawPorts n D)

def denseGridLoad (hn : 2≤n) (hd : 2≤D) : BinaryMap (compactCellsSize n D) (levelsSize n D D) where
  count := 2+loadGTSize n D
  rows := concatAt 2 firstPair (loadGTRows (compactCellsSize n D+2) n D
    (rowPorts n D) (colPorts n D) (denseRawPorts n D))
  out := denseGridOutput (compactCellsSize n D) n D (denseLoadBank n D)
  pos := denseLevels_pos hn hd
  safe := concat_safe (firstPair_safe _) (loadGT_safe (denseRawPorts_ready n D) D)
  ready := by
    rw [← Nat.add_assoc]
    exact denseGridOutput_ready (Nat.le_add_right ..) (loadGT_before (denseRawPorts_ready n D) D)

theorem denseGridLoad_action (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (J : Tableau n D) :
    ComputesBits (denseGridLoad hn hd) (code (cellInput J)) (lowerLevels n D D (gtRows J.2)) := by sorry

def denseGridReturn (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    BinaryMap (levelsSize n D D) (compactCellsSize n D) where
  count := columnSweepCost n D
  rows := columnSweepRows (levelsSize n D D) n D (denseGridInput n D)
  out := returnCells n D (expandGTBank (levelsSize n D D) n D)
    (columnSweepBank (levelsSize n D D) n D)
    (rowRankPort n (expandGTBank (levelsSize n D D) n D))
  pos := compactCellsPos hn hd
  safe := columnSweep_safe (denseGridInput_safe n D)
  ready := by
    obtain ⟨hx,hy,hr⟩ := columnSweep_before (levelsSize n D D) n D
    exact returnCells_safe hx hy (shrink_bank hr (denseSymbol_width hu))

theorem denseGridReturn_action (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (J : Tableau n D) :
    ComputesBits (denseGridReturn hn hd hu) (lowerLevels n D D (gtRows J.2)) (code (cellInput J)) := by sorry

def denseGridRoom (n D : ℕ) := levelsSize n D D + compactCellsSize n D +
  columnSweepCost n D + (2+loadGTSize n D) + 3

theorem denseGridIn (n D : ℕ) : levelsSize n D D ≤ denseGridRoom n D := by sorry

theorem denseGridOut (n D : ℕ) : compactCellsSize n D ≤ denseGridRoom n D := by sorry

def denseGridCodec (hn : 2≤n) (hd : 2≤D) (hu : D≤n) : Circuit (denseGridRoom n D) :=
  codec (denseGridReturn hn hd hu) (denseGridLoad hn hd)

theorem denseGridCodec_run (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (J : Tableau n D) :
    run (denseGridCodec hn hd hu)
      (ReachPad (denseGridIn n D) (ket (lowerLevels n D D (gtRows J.2)))) =
    ReachPad (denseGridOut n D) (ket (code (cellInput J))) := by sorry

theorem denseGridCodec_fee (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    (denseGridCodec hn hd hu).length ≤ 12*(columnSweepCost n D+(2+loadGTSize n D)) +
      levelsSize n D D + 2*compactCellsSize n D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Grid TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary generation of the dense grid converter -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

theorem denseRawPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseRawPorts (f q) (g q)) := by sorry

theorem denseGridInput_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseGridInput (f q) (g q)) := by sorry

theorem denseGridOutput_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hr : BinaryBank R) :
    TableBits (fun q => denseGridOutput (l q) (f q) (g q) (R q)) := by sorry

theorem denseLoadBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseLoadBank (f q) (g q)) := by sorry

theorem denseGridLoad_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => denseGridLoad (hn q) (hd q)) := by sorry

theorem denseGridReturn_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    BinaryPrinted (fun q => denseGridReturn (hn q) (hd q) (hu q)) := by sorry

theorem denseGridRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseGridRoom (f q) (g q)) := by sorry

theorem denseGridCodec_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseGridRoom (f q) (g q))
      (fun q => denseGridCodec (hn q) (hd q) (hu q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reading the sequence of row channels and accumulating all prefix partitions -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

open Transfer (pathCount)

def denseRowBits (n D : ℕ) (xs : List ℕ) := listWords n (bits D) (rowVal xs)

theorem denseRowBits_eq (l : SchurLabel n D) :
    SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val) =
      denseRowBits n D (entryRows l.2.2) := by sorry

def denseRowPorts (n D : ℕ) :=
  highBank (n*bits D) (bits D) (wordAt 0 (bits D))

def denseCounterLoc (n D j : ℕ) := n*bits D+2+stepCountCost (bits n)*j
def denseCounter (n D j : ℕ) := stepCountOut (denseCounterLoc n D j) (bits n)
def densePrior (n D j : ℕ) :=
  if j<D then fixedWord (n*bits D) 0 else denseCounter n D (j-D)

def denseCounts (n D : ℕ) :=
  concatAt 2 firstPair (tile (stepCountCost (bits n)) fun j =>
    stepCountRows (denseCounterLoc n D j) (n*bits D) (bits n) (j%D)
      (denseRowPorts n D (j/D)) (densePrior n D j))

theorem denseRowPorts_safe (n D : ℕ) :
    Available (n*bits D+2) n (bits n) (denseRowPorts n D) := by sorry

theorem denseCounter_before (n D : ℕ) (hj : j<k) :
    Accepts (denseCounterLoc n D k) (bits n) (denseCounter n D j) := by sorry

theorem densePrior_safe (n j : ℕ) (hd : 0<D) :
    Accepts (denseCounterLoc n D j) (bits n) (densePrior n D j) := by sorry

theorem denseCounts_safe (n D : ℕ) :
    Live (n*bits D) (countFee n D (bits n)) (denseCounts n D) := by sorry

theorem denseCounts_cell (hx : RowsValid xs n D (bits n))
    (hv : AtBits v 0 (denseRowBits n D xs))
    (hs : Runs (n*bits D) (countFee n D (bits n)) (denseCounts n D) v)
    (hr : r<D) (hi : i<n) :
    Encodes v (bits n) (denseCounter n D (r+D*i)) (pathCount xs (i+1) r) := by sorry

theorem denseCounts_run (hx : RowsValid xs n D (bits n))
    (hv : AtBits v 0 (denseRowBits n D xs))
    (hs : Runs (n*bits D) (countFee n D (bits n)) (denseCounts n D) v)
    (hj : j<n*D) : Encodes v (bits n) (denseCounter n D j) (partitionVal xs D j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible conversion of a standard tableau between row channels and prefix counts -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

theorem denseRows_pos (hn : 2≤n) (hd : 2≤D) : 0<n*bits D := by sorry

def denseCountMap (hn : 2≤n) (hd : 2≤D) : BinaryMap (n*bits D) (countSize n D (bits n)) where
  count := countFee n D (bits n)
  rows := denseCounts n D
  out := interleave (bits n) (denseCounter n D)
  pos := Nat.mul_pos (Nat.mul_pos (stdNonzero hn) (stdNonzero hd)) (prefix_positive (stdNonzero hn))
  safe := denseCounts_safe n D
  ready := by
    rw [countFee,← Nat.add_assoc]
    exact interleave_safe (k:=n*D) (fun _ hj => denseCounter_before n D hj)

def denseChangeMap (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    BinaryMap (countSize n D (bits n)) (n*bits D) where
  count := changeFee n D (bits n)
  rows := changeProgram n D (bits n)
  out := interleave (bits D) (changeResult n D (bits n))
  pos := denseRows_pos hn hd
  safe := changeProgram_safe n D (bits n)
  ready := by
    rw [changeFee,← Nat.add_assoc]
    have hh := denseBits_mono hu
    exact interleave_safe (fun _ hi j hj => changeBus_before n D (bits n)
      (cell_limit hi (Nat.sub_lt (stdNonzero hd) Nat.one_pos)) j (hj.trans_le (hh.trans (Nat.le_add_right _ _))))

theorem denseCountMap_action (hn : 2≤n) (hd : 2≤D) (hx : RowsValid xs n D (bits n)) :
    ComputesBits (denseCountMap hn hd) (denseRowBits n D xs) (partitionBits xs n D (bits n)) := by sorry

theorem denseChangeMap_action (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (hx : RowsValid xs n D (bits n)) :
    ComputesBits (denseChangeMap hn hd hu) (partitionBits xs n D (bits n)) (denseRowBits n D xs) := by sorry

def denseCountRoom (n D : ℕ) := n*bits D + countSize n D (bits n) +
  countFee n D (bits n) + changeFee n D (bits n) + 3

def denseRowCodec (hn : 2≤n) (hd : 2≤D) (hu : D≤n) : Circuit (denseCountRoom n D) :=
  codec (denseCountMap hn hd) (denseChangeMap hn hd hu)

theorem denseCountIn (n D : ℕ) : n*bits D ≤ denseCountRoom n D := by sorry

theorem denseCountOut (n D : ℕ) : countSize n D (bits n) ≤ denseCountRoom n D := by sorry

theorem denseRowCodec_run (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (denseRowCodec hn hd hu) (ReachPad (denseCountIn n D)
      (ket (SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val)))) =
    ReachPad (denseCountOut n D) (ket (sequenceBits l.2.2 D)) := by sorry

theorem denseRowCodec_fee (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    (denseRowCodec hn hd hu).length ≤ standardBudget n D := by sorry

theorem denseCountRoom_le (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    denseCountRoom n D ≤ standardBudget n D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Rows TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary generation of the row-channel converter -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

theorem denseRowPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseRowPorts (f q) (g q)) := by sorry

theorem denseCounterLoc_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => denseCounterLoc (f q) (g q) (e q)) := by sorry

theorem denseCounter_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseCounter (f q) (g q)) := by sorry

theorem densePrior_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => densePrior (f q) (g q)) := by sorry

theorem denseCounts_fast (hf : Fast f) (hg : Fast g) :
    TableRows (fun q => denseCounts (f q) (g q)) := by sorry

theorem denseCountMap_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => denseCountMap (hn q) (hd q)) := by sorry

theorem denseChangeMap_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    BinaryPrinted (fun q => denseChangeMap (hn q) (hd q) (hu q)) := by sorry

theorem denseCountRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseCountRoom (f q) (g q)) := by sorry

theorem denseRowCodec_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseCountRoom (f q) (g q))
      (fun q => denseRowCodec (hn q) (hd q) (hu q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The standard tableau register in SchurCode position order -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

abbrev densePathRoom (n D : ℕ) := denseCountRoom n D + standardWidth n D

theorem densePathIn (n D : ℕ) : n*bits D ≤ densePathRoom n D := by sorry

theorem densePathMid (n D : ℕ) : countSize n D (bits n) ≤ densePathRoom n D := by sorry

theorem densePathOut (n D : ℕ) : pathSpan n ≤ densePathRoom n D := by sorry

def densePathCodec (hn : 2≤n) (hd : 2≤D) (hu : D≤n) : Circuit (densePathRoom n D) :=
  widen (Nat.le_add_right _ (standardWidth n D)) (denseRowCodec hn hd hu) ++
  widen (Nat.le_add_left _ (denseCountRoom n D)) (dagger (standardConvert hn (stdNonzero hd)))

theorem densePathCodec_run (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (densePathCodec hn hd hu) (ReachPad (densePathIn n D)
      (ket (SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val)))) =
    ReachPad (densePathOut n D) (ket (standardIn l)) := by sorry

theorem densePathRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => densePathRoom (f q) (g q)) := by sorry

theorem densePathCodec_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => densePathRoom (f q) (g q))
      (fun q => densePathCodec (hn q) (hd q) (hu q)) := by sorry

theorem densePath_bound (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    (densePathCodec hn hd hu).length ≤ 2*standardBudget n D ∧
      densePathRoom n D ≤ 2*standardBudget n D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A clean final conversion of both BCH label registers -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

def denseOutWidth (n D : ℕ) := adjacentSize (levelsSize n D D) (compactCellsSize n D)
  (pathSpan n) (denseGridRoom n D) (densePathRoom n D)

def denseOutBody (hd : 2≤D) (hu : D≤n) : Circuit (denseOutWidth n D) :=
  adjacent (denseLevels_pos (hd.trans hu) hd) (compactCellsPos (hd.trans hu) hd)
    (standardPath (hd.trans hu)) (denseGridCodec (hd.trans hu) hd hu)
    (densePathCodec (hd.trans hu) hd hu)

/-- Final conversion on the small-alphabet domain, with the empty circuit elsewhere. -/
def denseOut (n D : ℕ) : Circuit (denseOutWidth n D) :=
  if h : 2≤D ∧ D≤n then denseOutBody h.1 h.2 else []

theorem denseOut_eq (hd : 2≤D) (hu : D≤n) : denseOut n D = denseOutBody hd hu := by sorry

theorem denseOutIn (n D : ℕ) : denseSpan n D ≤ denseOutWidth n D := by sorry

theorem denseOutOut (n D : ℕ) : SchurCode.wires n D ≤ denseOutWidth n D := by sorry

theorem denseOut_transport (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    basisTransport (denseOut n D) (denseOutIn n D) (denseOutOut n D)
      (denseLabel l) (SchurCode.output l) := by sorry

theorem denseOut_run (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (denseOut n D) (basisPad (denseOutWidth n D) (denseLabel l)) =
      basisPad (denseOutWidth n D) (SchurCode.output l) := by sorry

theorem denseOut_reverse (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (dagger (denseOut n D)) (basisPad (denseOutWidth n D) (SchurCode.output l)) =
      basisPad (denseOutWidth n D) (denseLabel l) := by sorry

theorem denseOutWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseOutWidth (f q) (g q)) := by sorry

theorem denseOut_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseOutWidth (f q) (g q)) (fun q => denseOut (f q) (g q)) := by sorry

theorem denseOut_reverse_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseOutWidth (f q) (g q))
      (fun q => dagger (denseOut (f q) (g q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Length and width of the final conversion -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

def denseOutCharge (n D : ℕ) :=
  400000*gridVolume n D + 8*levelsSize n D D + 20*standardBudget n D

theorem denseOut_resources (hd : 2≤D) (hu : D≤n) :
    (denseOut n D).length ≤ denseOutCharge n D ∧ denseOutWidth n D ≤ denseOutCharge n D := by sorry

def denseOutScale (n D : ℕ) := n*(D+3)^4*(bits n+1)^5

theorem denseGridVolume_le (_hd : 2≤D) (hu : D≤n) :
    gridVolume n D ≤ 2*denseOutScale n D := by sorry

theorem denseLevels_le (_hd : 2≤D) (hu : D≤n) :
    levelsSize n D D ≤ 24*denseOutScale n D := by sorry

theorem denseStandard_le (n D : ℕ) : standardBudget n D ≤ 1100*denseOutScale n D := by sorry

theorem denseOut_bound (hd : 2≤D) (hu : D≤n) :
    (denseOut n D).length ≤ 1000000*n*(D+3)^4*(bits n+1)^5 ∧
      denseOutWidth n D ≤ 1000000*n*(D+3)^4*(bits n+1)^5 := by sorry

theorem denseOut_reverse_bound (hd : 2≤D) (hu : D≤n) :
    (dagger (denseOut n D)).length ≤ 1000000*n*(D+3)^4*(bits n+1)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Stream
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The letter stream, initialized with empty GT bands -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

def streamWord (n D : ℕ) (X : ℕ → ℕ → ℕ) (z : Fin n → ℕ) : Bits (denseSpan n D) :=
  join (lowerLevels n D D X) (SchurCode.pack (fun i => channelBand D (z i)))

theorem streamWord_label (l : SchurLabel n D) :
    streamWord n D (gtRows l.2.1) (fun i => (SchurCode.position l i).1.val) = denseLabel l := by sorry

theorem streamZeroBands (n D : ℕ) : lowerLevels n D D 0 = zeros (levelsSize n D D) := by sorry

def streamInitialPorts (n D : ℕ) :=
  joinAt (levelsSize n D D) (fun _ => digitLength n D)
    (interleave (bits D) (highBank (digitLength n D) (SmallValid.bits D)
      (wordAt 0 (SmallValid.bits D))))

def streamOriginalPorts (n D : ℕ) :=
  interleave (SmallValid.bits D) (wordAt (0+levelsSize n D D) (bits D))

theorem streamInitial_safe (n D : ℕ) :
    Accepts (digitLength n D+2) (denseSpan n D) (streamInitialPorts n D) := by sorry

theorem streamOriginal_safe (n D : ℕ) :
    Accepts (denseSpan n D+2) (digitLength n D) (streamOriginalPorts n D) := by sorry

theorem streamInitial_run (x : Tableaux.Word n D) :
    (tapRule (streamInitial_safe n D)).Maps (code (digitInput x))
      (streamWord n D 0 (fun i => (x i).val)) := by sorry

theorem streamOriginal_run (x : Tableaux.Word n D) :
    (tapRule (streamOriginal_safe n D)).Maps (streamWord n D 0 (fun i => (x i).val))
      (code (digitInput x)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO In
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible initialization of the small-alphabet BCH state -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

def denseInWidth (n D : ℕ) := SchurCode.wires n D + denseSpan n D + 3

theorem denseInIn (n D : ℕ) : SchurCode.wires n D ≤ denseInWidth n D := by sorry

theorem denseInOut (n D : ℕ) : denseSpan n D ≤ denseInWidth n D := by sorry

theorem streamWord_fits (n D : ℕ) : digitLength n D+denseSpan n D+2 < denseInWidth n D := by sorry

theorem streamInput_pos (hn : 2≤n) (hd : 2≤D) : 0<digitLength n D := by sorry

theorem streamWord_pos (hn : 2≤n) (hd : 2≤D) : 0<denseSpan n D := by sorry

def denseInBody (hn : 2≤n) (hd : 2≤D) : Circuit (denseInWidth n D) :=
  wireBridge (tapRule (streamInitial_safe n D)) (tapRule (streamOriginal_safe n D))
    (streamInput_pos hn hd) (streamWord_pos hn hd) (streamWord_fits n D)

def denseIn (n D : ℕ) : Circuit (denseInWidth n D) :=
  if h : 2≤D ∧ D≤n then denseInBody (h.1.trans h.2) h.1 else []

theorem denseIn_eq (hd : 2≤D) (hu : D≤n) : denseIn n D = denseInBody (hd.trans hu) hd := by sorry

theorem denseIn_run (hd : 2≤D) (hu : D≤n) (x : Tableaux.Word n D) :
    run (denseIn n D) (basisPad (denseInWidth n D) (SchurCode.input x)) =
      basisPad (denseInWidth n D) (streamWord n D 0 (fun i => (x i).val)) := by sorry

theorem denseIn_reverse (hd : 2≤D) (hu : D≤n) (x : Tableaux.Word n D) :
    run (dagger (denseIn n D)) (basisPad (denseInWidth n D)
      (streamWord n D 0 (fun i => (x i).val))) =
      basisPad (denseInWidth n D) (SchurCode.input x) := by sorry

theorem denseSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseSpan (f q) (g q)) := by sorry

theorem denseInWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseInWidth (f q) (g q)) := by sorry

theorem streamInitial_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => streamInitialPorts (f q) (g q)) := by sorry

theorem streamOriginal_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => streamOriginalPorts (f q) (g q)) := by sorry

theorem denseIn_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseInWidth (f q) (g q)) (fun q => denseIn (f q) (g q)) := by sorry

theorem denseIn_reverse_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseInWidth (f q) (g q))
      (fun q => dagger (denseIn (f q) (g q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO In Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bounds for initializing the input stream -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

theorem denseIn_budget (hd : 2≤D) (hu : D≤n) :
    1 ≤ denseOutScale n D ∧ SchurCode.wires n D ≤ 5*denseOutScale n D ∧
      denseSpan n D ≤ 25*denseOutScale n D := by sorry

theorem denseIn_bound (hd : 2≤D) (hu : D≤n) :
    (denseIn n D).length ≤ 110*n*(D+3)^4*(bits n+1)^5 ∧
      denseInWidth n D ≤ 110*n*(D+3)^4*(bits n+1)^5 := by sorry

theorem denseIn_reverse_bound (hd : 2≤D) (hu : D≤n) :
    (dagger (denseIn n D)).length ≤ 110*n*(D+3)^4*(bits n+1)^5 := by sorry

end FourierSchur.SmallUniform

end
end
