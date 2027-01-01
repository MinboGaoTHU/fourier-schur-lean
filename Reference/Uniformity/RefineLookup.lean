import Reference.Uniformity.RefinementAmplify
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.Uniformity.DenseIOLayoutMap
import Reference.Uniformity.RankTM
import Reference.CircuitPrimitives.CountPhase
import Reference.Arithmetic.ModularOperations
import Reference.ExteriorPowers.MomentEstimates
import Reference.Uniformity.PositiveMatchNorm
import Reference.Uniformity.StageIOBounds
import Reference.Uniformity.RefineSlotPrefix
import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.BranchBchRate
import Reference.Uniformity.GeneratedCircuits

-- Small Uniform Chronology Refine Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical lookup and clean transfer with uniform parameters -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

theorem stripLookup_emit_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hi : Fast h)
    (hn : ∀ q, 0<f q) (hw : ∀ q, 0<e q) (ha : Fast a)
    (hN : ∀ q, rfPrefixSpan (f q) (g q)+f q*e q+stripLookupFee (f q) (g q) (e q)+3 ≤ a q) :
    Uniform parameters a (fun q => mapEmit
      (stripLookup (f q) (g q) (e q) (h q) (hn q) (hw q)) (hN q)) := by sorry

theorem stripLookup_emit_run (hn : 0<n) (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (l : Fin n) (hT : Refines J.2 T) (ht : l.val ≤ t)
    (hN : rfPrefixSpan n d+n*w+stripLookupFee n d w+3 ≤ N) :
    run (mapEmit (stripLookup n d w l.val hn hw) hN) (basisPad N (rfPrefixBits J t T)) =
      basisPad N (join (rfPrefixBits J t T) (rfWord n w (rfTape (StripLaw.pool J.2 T l)))) := by sorry

theorem stripLookup_emit_bound (hn : 0<n) (hw : 0<w) (k : ℕ)
    (hN : rfPrefixSpan n d+n*w+stripLookupFee n d w+3 ≤ N) :
    (mapEmit (stripLookup n d w k hn hw) hN).length ≤
      33721*n^2*(bits d+bits n+w+1)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Decoder Cost Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Factoring alphabet bit length out of the decoder overhead -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open SmallCycleControl (bits)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}

theorem pdBits_add (d n : ℕ) : bits (d+n) ≤ bits d+bits n := by sorry

theorem pdScale_base (n d : ℕ) :
    n*(bits d+bits n+1) ≤ n*(bits d+1)*(bits n+1) := by sorry

theorem pdScale_capacity (n d : ℕ) :
    n*(bits (d+n)+bits n+1) ≤ 2*n*(bits d+1)*(bits n+1) := by sorry

theorem pdPacket_price (n d : ℕ) :
    packetInScale n d ≤ n*(bits d+1)*(bits n+1)^3 := by sorry

theorem pdPacket_capacity (n d : ℕ) :
    packetInScale n (d+n) ≤ 2*n*(bits d+1)*(bits n+1)^3 := by sorry

theorem rfDecoder_sharp (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d) (C : Circuit N) :
    rfDecoderWidth n d N + (rfDecoder hn C).length ≤
      N+C.length + 36000*n*(bits d+1)*(bits n+1)^3 := by sorry

theorem rfDecoder_capacity (hn : rfPrefixSpan n (d+n) ≤ N) (hn₂ : 2≤n) (C : Circuit N) :
    rfDecoderWidth n (d+n) N + (rfDecoder hn C).length ≤
      N+C.length + 72000*n*(bits d+1)*(bits n+1)^3 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Rack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Memory layout of a complete controlled sweep -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

def psRack (m a b e : ℕ) := m*(a+b+1+e)+a

def psRackBits (a e : ℕ) (s : Fin m → Bits b) (z : Bits m) : Bits (psRack m a b e) :=
  join (SchurCode.pack
    (fun i => join (join (join (zeros a) (s i)) (psFlag (z i))) (zeros e))) (zeros a)

theorem psRack_fast (hm : Fast n') (ha : Fast a') (hb : Fast w') (he : Fast e') :
    Fast (fun q => psRack (n' q) (a' q) (w' q) (e' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Spin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent dyadic coin driven by a uniformly printed probability map -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {F : BinaryMap n w} {x : Bits n} {y : BitVec w}

theorem psCodec_run {G : BinaryMap w n} {z : Bits w} (hn : bridgeRoom F G≤N)
    (hf : ComputesBits F x z) (hg : ComputesBits G z x) :
    run (widen hn (codec F G)) (basisPad N x) = basisPad N z := by sorry

def psNeeded (F : BinaryMap n w) (p : ℕ) := n+n+w+F.count+8+positiveCoinWidth w p

theorem psPre_fit (hn : 0<n) (hf : psNeeded F p≤N) :
    bridgeRoom (psPre hn F) (BinaryMap.fst hn w) ≤ N := by sorry

theorem psPost_fit (hn : 0<n) (hf : psNeeded F p≤N) :
    bridgeRoom (psPost hn F) (psReverse hn w) ≤ N := by sorry

theorem psCoin_fit (hf : psNeeded F p≤N) : n+positiveCoinWidth w p ≤ N := by sorry

def psSpin (hn : 0<n) (hf : psNeeded F p≤N) :=
  widen (psPre_fit hn hf) (codec _ _) ++
  widen (psCoin_fit hf) (carry n (positiveCoin w p)) ++
  dagger (widen (psPost_fit hn hf) (codec _ _))

theorem ComputesBits.single {x : Bits n} {u v : Bits w} (hu : ComputesBits F x u)
    (hv : ComputesBits F x v) : u=v := by sorry

theorem psAxis (F : BinaryMap n w) (p : ℕ) :
    ∃ A : Bits n → BlockFlow (positiveCoinWidth w p),
    (∀ x, (A x).Implements (positiveCoin w p) ((2:ℝ)^p)⁻¹) ∧
    ∀ x (y : BitVec w), ComputesBits F x (code y) →
    (A x).step (basisPad (positiveCoinWidth w p) (code y)) (pcTarget (positiveCoinWidth w p) y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Price Channel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Including all reflections gives a quadratic bound per refining insertion -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

def rfChannelConstant := 300*(rfPriceConstant+40)

theorem rfSignal_cost (hn : 0<n) (a p : ℕ) :
    (rfSignal n a p).length ≤ (24*rfPriceConstant+180)*rfScale n a p := by sorry

theorem rfChannelRoom_cost (hn : 0<n) (a p : ℕ) :
    rfChannelRoom n a p ≤ rfChannelConstant*rfScale n a p := by sorry

theorem rfChannel_cost (hn : 0<n) (a p : ℕ) :
    (rfChannel n a p).length ≤ rfChannelConstant*2^a*rfScale n a p := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A literal single Fourier sublist isolated from all preparation and decoding gates -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

def pvAfter (r : ℕ) (A : Circuit n) : Circuit (n+r) := widen (Nat.le_add_right ..) A
def pvBefore (r : ℕ) (A : Circuit n) : Circuit (r+n) := widen (Nat.le_add_left ..) A

theorem pvAfter_append (r : ℕ) (A B : Circuit n) :
    pvAfter r (A++B) = pvAfter r A ++ pvAfter r B := by sorry

theorem pvBefore_append (r : ℕ) (A B : Circuit n) :
    pvBefore r (A++B) = pvBefore r A ++ pvBefore r B := by sorry

theorem pvAfter_length (r : ℕ) (A : Circuit n) : (pvAfter r A).length = A.length := by sorry

theorem pvBefore_length (r : ℕ) (A : Circuit n) : (pvBefore r A).length = A.length := by sorry

def pvOne (d q N : ℕ) (c : Circuit (W n+b)) : Circuit (pvWholeWidth n d q b N) :=
  pvBefore (pvFrontWidth n d q)
    (pvAfter (pvCleanWidth n d)
      (pvAfter (pvDecodeWidth n N) (pvAfter (pvRouteWidth n d) (pvMiddle d c))))

def pvPrelude (hn : 2≤n) (hd : 2≤d) (q b N : ℕ) : Circuit (pvWholeWidth n d q b N) :=
  pvAfter (pvEndWidth n d b N) (pvFront hn hd q)

def pvEpilogue (hn : 2≤n) (hd : 2≤d) (q b : ℕ) (C : Circuit N) :
    Circuit (pvWholeWidth n d q b N) :=
  pvBefore (pvFrontWidth n d q)
    (pvTie (pvTie (pvBefore (pvMiddleWidth n d b) (pvRoute n d)) (pvDecode n C))
      (pvClean hn hd))

theorem pvTie_out (A : Circuit n) (B : Circuit m) :
    pvTie A B = pvAfter m A ++ pvBefore n B := by sorry

theorem pvWeave_split (P : Circuit n) (X : Circuit m) (Q : Circuit k) (R : Circuit t) (S : Circuit p) :
    pvTie P (pvTie (pvTie (pvTie X Q) R) S) =
      pvAfter (m+k+t+p) P ++
      (pvBefore n (pvAfter p (pvAfter t (pvAfter k X))) ++
        pvBefore n (pvTie (pvTie (pvBefore m Q) R) S)) := by sorry

theorem pvWhole_split (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    pvWhole hn hd q c C = pvPrelude hn hd q b N ++
      (pvOne d q N c ++ pvEpilogue hn hd q b C) := by sorry

theorem pvDagger_append (A B : Circuit n) :
    dagger (A++B) = dagger B ++ dagger A := by sorry

theorem pvWhole_split_reverse (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    dagger (pvWhole hn hd q c C) = dagger (pvEpilogue hn hd q b C) ++
      dagger (pvOne d q N c) ++ dagger (pvPrelude hn hd q b N) := by sorry

theorem pvOne_length (d q N : ℕ) (c : Circuit (W n+b)) : (pvOne d q N c).length = c.length := by sorry

theorem pvWhole_length (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    (pvWhole hn hd q c C).length = c.length +
      ((pvPrelude hn hd q b N).length + (pvEpilogue hn hd q b C).length) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Readout Generated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A polynomial independent of the chosen count bit and its parent register. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}

open ElementarySize (IsPolynomial const)
open scoped Real

def coefficient := ⌈30+backend.K⌉₊
def allowance (q : ℕ) := coefficient * (span q+1)^6

theorem allowance_poly : IsPolynomial allowance := by sorry

theorem cap_bound (q : ℕ) :
    MainHorner.cap backend (by decide : 0<1) (span_pos q) ≤ allowance q := by sorry

theorem execute_fee (hq : 1 ≤ q) (j : Fin b) :
    (execute q j).length ≤ 12*(budget q+budget q) + CountGate.size q + 2*CountGate.size q := by sorry

theorem execute_bound : ∃ P, IsPolynomial P ∧ ∀ q b (j : Fin b), 1≤q →
    aux q ≤ P q ∧ (execute q j).length ≤ P q := by sorry

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Accum Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The retained pair determines the tableau and all current keys -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open NandCompiler (join ket)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys)
open scoped Classical
variable {n d h N L : ℕ} {δ : ℝ}

theorem psData_injective : Function.Injective (decodeData (n:=n) (d:=d)) := by sorry

theorem psSource_injective :
    Function.Injective (fun p : Tableau n d × Keys n h => psSource p.1 p.2) := by sorry

theorem psSource_zero (J : Tableau n d) (K : Keys n 0) (N : ℕ) :
    basisPad N (psSource J K) = basisPad N (decodeData J) := by sorry

def psAccumState (N h : ℕ) (c : Bool) (J : Tableau n d) : Space N :=
  ∑ K : Keys n h, (Real.sqrt (RefineKeys.weight (psOrderSites c J) K):ℂ) • basisPad N (psSource J K)

theorem psAccum_zero (N : ℕ) (c : Bool) (J : Tableau n d) :
    psAccumState N 0 c J = basisPad N (decodeData J) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Dock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Moving a retained history to and from a trailing register -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open NandCompiler (join ket zeros)
open GridFlagAux Control ShuffleLift
open SmallCycleControl (bits)
open LabelConversion (Tableau)
open Tableaux (SYT)
open RefineCode (Keys sites consecutive)
open RefineKeys (weight)
open scoped Classical InnerProductSpace
variable {n d h m N w a b : ℕ} {δ ε : ℝ}
variable {f g e l t : ℕ → ℕ}

namespace PSTail

theorem pad_self (x : Bits n) : basisPad n x = ket x := by sorry

theorem pad_more (hn : n ≤ m) (hm : m ≤ N) (x : Bits n) :
    ReachPad hm (basisPad m x) = basisPad N x := by sorry

theorem pad_extend (x : Bits a) (m : ℕ) :
    basisPad (a+m) x = ket (join x (zeros m)) := by sorry

theorem dock_layout (h : a ≤ N) (x : Bits a) (y : Bits w) :
    slot (flat N w) y (basisPad N x) =
    basisPad (N+w) (join x (join (zeros (N-a)) y)) := by sorry

theorem dock_range (h : a < N) (w : ℕ) : a+(N-a+w) ≤ N+w := by sorry

def dock (h : a < N) (w : ℕ) : Circuit (N+w) :=
  widen (dock_range h w) (SchurControl.carry a (shift (N-a) w))

theorem dock_run (h : a < N) (x : Bits a) (y : Bits w) :
    run (dock h w) (slot (flat N w) y (basisPad N x)) =
      basisPad (N+w) (join x y) := by sorry

theorem undock_run (h : a < N) (x : Bits a) (y : Bits w) :
    run (dagger (dock h w)) (basisPad (N+w) (join x y)) =
      slot (flat N w) y (basisPad N x) := by sorry

theorem dock_length (h : a < N) (w : ℕ) : (dock h w).length = w := by sorry

theorem dock_print (hf : Fast f) (hg : Fast g) (he : Fast e) (h : ∀ q, f q < g q) :
    Uniform parameters (fun q => g q+e q) (fun q => dock (h q) (e q)) := by sorry

theorem flat_print {C : ∀ q, Circuit (g q)} (hf : Fast f) (hg : Fast g)
    (hc : Uniform parameters g C) :
    Uniform parameters (fun q => g q+f q) (fun q => place (flat (g q) (f q)) (C q)) := by sorry

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Ordering row-major cells by symbol, refinement key and column -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

def blockKey (P : Sites n d) (K : Keys n h) (i : Fin n) : Word (psBlockWidth d h) :=
  ⟨field h (P.letter i).val (K i).val,field_bound (decodeCoord_fits _) (K i).isLt⟩

def key (P : Sites n d) (K : Keys n h) (i : Fin n) : Word (psKeyWidth n d h) :=
  ⟨field (bits n) (blockKey P K i).val (P.col i).val,
    field_bound (blockKey P K i).isLt (decodeCoord_fits _)⟩

theorem flagFits (b : Bool) : b.toNat < 2^1 := by sorry

def jobs (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    RoutingRecord.Data (psKeyWidth n d h) (psPayloadWidth n) n :=
  fun i => (key (psOrderSites c J) K i, ⟨field 1 (psRow c J i).val (Z i).toNat,
    field_bound (decodeCoord_fits _) (flagFits _)⟩)

theorem key_mono (P : Sites n d) (K : Keys n h) :
    StrictMono (key P K ∘ RefineCode.order P K) := by sorry

theorem sorted (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    {σ : Equiv.Perm (Fin n)}
    (ho : ∀ i j, i≤j → (jobs c J K Z (σ i)).1 ≤ (jobs c J K Z (σ j)).1) :
    σ = RefineCode.order (psOrderSites c J) K := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Ports Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform placement of the strip tape and the extracted history slot -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def rfPortsWidth (n d w : ℕ) := rfSwapWidth n d w + stripLookupFee n d w

theorem rfPorts_lookup (n d w : ℕ) :
    rfPrefixSpan n d+n*w+stripLookupFee n d w+3 ≤ rfPortsWidth n d w := by sorry

theorem rfPorts_swap (n d w : ℕ) : rfSwapWidth n d w ≤ rfPortsWidth n d w := by sorry

theorem rfPorts_fit (n d w : ℕ) :
    rfPrefixSpan n d+(n*w+bits n) ≤ rfPortsWidth n d w := by sorry

theorem rfPorts_in (n d w : ℕ) : rfPrefixSpan n d ≤ rfPortsWidth n d w := by sorry

def rfPorts (n d w k : ℕ) (hk : k<n) (hw : 0<w) : Circuit (rfPortsWidth n d w) :=
  mapEmit (stripLookup n d w k (Nat.zero_lt_of_lt hk) hw) (rfPorts_lookup n d w) ++
    widen (rfPorts_swap n d w) (rfSwapWord n d w k hk)

theorem rfPortsWidth_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => rfPortsWidth (f q) (g q) (e q)) := by sorry

theorem rfPorts_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hi : Fast h)
    (hk : ∀ q, h q<f q) (hw : ∀ q, 0<e q) :
    Uniform parameters (fun q => rfPortsWidth (f q) (g q) (e q))
      (fun q => rfPorts (f q) (g q) (e q) (h q) (hk q) (hw q)) := by sorry

theorem rfPorts_relocate (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    run (widen (rfPorts_swap n d w) (rfSwapWord n d w k hk))
      (basisPad (rfPortsWidth n d w) (join x y)) =
    basisPad (rfPortsWidth n d w) (join (rfMasked n d k x) (join y (rfSelected n d k x))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Absorbing alphabet expansion into a single logarithmic factor -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {ε : ℝ} {f g : ℕ → ℕ}

theorem psClock_dominates (n q : ℕ) :
    bits n+bits q+1 ≤ psClock n q := by sorry

theorem psClock_time (n q : ℕ) : bits n+1 ≤ psClock n q := by sorry

theorem psClock_expanded (n d q : ℕ) :
    bits (d+n)+1 ≤ (bits d+1)*psClock n q := by sorry

theorem psClock_enlarge (f : ℕ → ℕ) (n d q : ℕ) :
    n*(bits (d+n)+1)*f (psClock n q) ≤
      n*(bits d+1)*(psClock n q*f (psClock n q)) := by sorry

theorem psClock_cost_real {F : ℕ} {x : ℝ} (hd : 2≤d) (h : (F:ℝ) ≤ x) :
    ((n*(bits d+1)*F:ℕ):ℝ) ≤ 3*(n:ℝ)*GateBounds.bits d*x := by sorry

theorem psClock_schur_rate (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((n*(bits d+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s := by sorry

theorem psClock_padded_rate (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((n*(bits (d+n)+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Decoder Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The same logarithmic precision scale at fixed and variable capacities -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open SmallCycleControl (bits)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}

theorem cosetFrontScale_sharp (n d q : ℕ) :
    cosetFrontScale n d q ≤ n*(bits d+1)*(bits n+bits q+1)^5 := by sorry

theorem cosetFrontScale_capacity (n d q : ℕ) :
    cosetFrontScale n (d+n) q ≤ 2*n*(bits d+1)*(bits n+bits q+1)^5 := by sorry

theorem cosetFront_sharp (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    cosetFrontWidth n d q + (cosetFront n d q).length ≤
      163000000*n*(bits d+1)*(bits n+bits q+1)^5 := by sorry

theorem pvFront_sharp (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvFrontWidth n d q + (pvFront hn hd q).length ≤
      326000000*n*(bits d+1)*(bits n+bits q+1)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Injecting packed data and flag addresses into a sweep workspace -/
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
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

open NandCompiler (zeros)
open SchurCode (pack)
variable {a' b' m' e' r' : ℕ → ℕ} {r : ℕ}

namespace PositiveRoute
variable {P : DataBank} {s : Fin m → Bits b} {d : ℕ}

theorem collect (h : ∀ i : Fin m, Reads v (P i.val) (s i)) :
    Reads v (interleave b P) (pack s) := by sorry

theorem atRow (hx : AtBits v 0 (pack s)) (i : Fin m) :
    AtBits v (b*i.val) (s i) := by sorry

def placeRow (n a b : ℕ) (X : ℕ → ℕ) (i : ℕ) :=
  joinAt (a+b+1)
    (joinAt (a+b)
      (joinAt a (fun _ => n) (wordAt 0 b i))
      (fun _ => X i))
    (fun _ => n)

def placeAll (n m a b e : ℕ) (X : ℕ → ℕ) :=
  joinAt (m*(a+b+1+e)) (interleave (a+b+1+e) (placeRow n a b X)) (fun _ => n)

theorem placeAll_safe (hs : m*b ≤ n) (hf : Accepts (n+1) m X) (a e : ℕ) :
    Accepts (n+1) (psRack m a b e) (placeAll n m a b e X) := by sorry

theorem placeAll_read {z : Bits m} (a e : ℕ) (hx : AtBits v 0 (pack s)) (hz : Reads v X z)
    (hn : v n = false) :
    Reads v (placeAll n m a b e X) (psRackBits a e s z) := by sorry

theorem placeAll_fast (hn : Fast f) (hm : Fast m') (ha : Fast a') (hb : Fast b')
    (he : Fast e') (hx : TableBits S) :
    TableBits (fun q => placeAll (f q) (m' q) (a' q) (b' q) (e' q) (S q)) := by sorry

end PositiveRoute

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Spin Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous scalar-error bound on every superposition of classical inputs -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

def psAmp (y : BitVec w) (f : Bool) : ℂ := (pcAmp y (!f) : ℂ)

theorem psTarget_swap (y : BitVec w) (N : ℕ) :
    pcTarget N y = ∑ f : Bool, psAmp y f • basisPad N (pcLabel y (!f)) := by sorry

theorem psSpin_ok {F : BinaryMap n w} (hn : 0<n) (hf : psNeeded F p≤N) :
    ∃ R : BlockFlow N, R.Implements (psSpin hn hf) ((2:ℝ)^p)⁻¹ ∧
      ∀ x (y : BitVec w), ComputesBits F x (code y) →
      R.step (basisPad N x)
        (∑ f : Bool, psAmp y f • basisPad N (join x (psFlag f))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Triple
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single binary machine for triples of length, alphabet, and reciprocal accuracy -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

abbrev pvParameter := FourierSchur.Uniform.Instance

def pvEncode (x : pvParameter) := Nat.pair x.1 (Nat.pair x.2.1 x.2.2)

def pvOpen (j : ℕ) : pvParameter :=
  (j.unpair.1, j.unpair.2.unpair.1, j.unpair.2.unpair.2)

theorem pvOpen_encode (x : pvParameter) : pvOpen (pvEncode x) = x := by sorry

theorem pvEncode_open (j : ℕ) : pvEncode (pvOpen j) = j := by sorry

theorem pvMachine {D : ∀ i, Circuit (l i)} (hD : Uniform parameters l D) :
    Uniform FourierSchur.Uniform.params (fun x => l (pvEncode x)) (fun x => D (pvEncode x)) := by sorry

theorem pvUnpack {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform FourierSchur.Uniform.params w D) :
    Uniform parameters (fun j => w (pvOpen j)) (fun j => D (pvOpen j)) := by sorry

theorem pvReindex {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform FourierSchur.Uniform.params w D)
    (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Uniform parameters (fun j => w (f j,g j,h j)) (fun j => D (f j,g j,h j)) := by sorry

def pvN (j : ℕ) := max 2 j.unpair.1
def pvD (j : ℕ) := max 2 j.unpair.2.unpair.1
def pvQ (j : ℕ) := max 10 j.unpair.2.unpair.2

theorem pvN_fast : Fast pvN := by sorry

theorem pvD_fast : Fast pvD := by sorry

theorem pvQ_fast : Fast pvQ := by sorry

theorem pvN_pos (j : ℕ) : 2 ≤ pvN j := by sorry

theorem pvD_pos (j : ℕ) : 2 ≤ pvD j := by sorry

theorem pvQ_pos (j : ℕ) : 10 ≤ pvQ j := by sorry

def pvAsk (j : ℕ) : pvParameter := (pvN j,pvD j,3*pvQ j)

theorem pvAsk_encode (hn : 2≤n) (hd : 2≤d) (hq : 10≤q) :
    pvAsk (pvEncode (n,d,q)) = (n,d,3*q) := by sorry

theorem pvAsk_print {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform FourierSchur.Uniform.params w D) :
    Uniform parameters (fun j => w (pvAsk j)) (fun j => D (pvAsk j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Accum Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact extension of the coherent key state and additive composition over any number of layers -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open NandCompiler (join ket)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys)
open scoped Classical
variable {n d h N L : ℕ} {δ : ℝ}

def psAccumBranch (N : ℕ) (c : Bool) (J : Tableau n d) (K : Keys n h) : Space N :=
  ∑ z : Bits n, (Real.sqrt (COneLaw.P (RefineLists.lists (psOrderSites c J) K)
    (z ∘ RefineCode.order (psOrderSites c J) K)):ℂ) •
      basisPad N (psSource J (RefineKeys.append K z))

theorem psAccum_succ (N h : ℕ) (c : Bool) (J : Tableau n d) :
    psAccumState N (h+1) c J =
      ∑ K : Keys n h, (Real.sqrt (RefineKeys.weight (psOrderSites c J) K):ℂ) •
        psAccumBranch N c J K := by sorry

theorem psAccum_step {R : BlockFlow N} (c : Bool) (J : Tableau n d)
    (ht : ∀ K : Keys n h, R.step (basisPad N (psSource J K)) (psAccumBranch N c J K)) :
    R.step (psAccumState N h c J) (psAccumState N (h+1) c J) := by sorry

theorem psAccum_range (c : Bool) (D : ℕ → Circuit N) (t : ℕ)
    (ht : ∀ h < t, ∃ R : BlockFlow N, R.Implements (D h) δ ∧
      ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K)) (psAccumBranch N c J K)) :
    ∃ R : BlockFlow N, R.Implements (rowRange D t) ((t:ℝ)*δ) ∧
      ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N t c J) := by sorry

end FourierSchur.SmallUniform

end
end
