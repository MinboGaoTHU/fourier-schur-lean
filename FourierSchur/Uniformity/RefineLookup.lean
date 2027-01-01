import FourierSchur.Uniformity.RefinementAmplify
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.Uniformity.DenseIOLayoutMap
import FourierSchur.Uniformity.RankTM
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Uniformity.PositiveMatchNorm
import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.Uniformity.RefineSlotPrefix
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.Uniformity.GeneratedCircuits

-- Small Uniform Chronology Refine Lookup
section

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
      (stripLookup (f q) (g q) (e q) (h q) (hn q) (hw q)) (hN q)) :=
  mapEmit_print (rfPrefixSpan_fast hf hg) (nprod hf he) ha (stripLookup_print hf hg he hi hn hw) hN

theorem stripLookup_emit_run (hn : 0<n) (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (l : Fin n) (hT : Refines J.2 T) (ht : l.val ≤ t)
    (hN : rfPrefixSpan n d+n*w+stripLookupFee n d w+3 ≤ N) :
    run (mapEmit (stripLookup n d w l.val hn hw) hN) (basisPad N (rfPrefixBits J t T)) =
      basisPad N (join (rfPrefixBits J t T) (rfWord n w (rfTape (StripLaw.pool J.2 T l)))) := by
  let F := stripLookup n d w l.val hn hw
  have hu := window_transfer (bridgeSlot F hN) F.safe F.ready (stripLookup_eval hn hw J T l hT ht)
  have ha : rfPrefixSpan n d ≤ N := by omega
  have hb : rfPrefixSpan n d+n*w ≤ N := by omega
  rw [basisPad_eq ha,basisPad_eq hb]
  exact transfer_clean hu ((Nat.le_add_right _ _).trans hN) ha hb

theorem stripLookup_emit_bound (hn : 0<n) (hw : 0<w) (k : ℕ)
    (hN : rfPrefixSpan n d+n*w+stripLookupFee n d w+3 ≤ N) :
    (mapEmit (stripLookup n d w k hn hw) hN).length ≤
      33721*n^2*(bits d+bits n+w+1)^2 := by
  let F := stripLookup n d w k hn hw
  have hu := (window_cost (bridgeSlot F hN) F.safe F.ready).2
  have ha : n*w ≤ n^2*(bits d+bits n+w+1)^2 :=
    Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      ((show w ≤ bits d+bits n+w+1 by omega).trans (Nat.le_self_pow (by decide) _))
  refine hu.trans ((Nat.add_le_add (Nat.mul_le_mul_left 12 (stripLookup_bound hn d w)) ha).trans_eq ?_)
  unfold stripLookupCost
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Decoder Cost Scale
section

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

theorem pdBits_add (d n : ℕ) : bits (d+n) ≤ bits d+bits n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [pow_add]
  have h : d+n+1 ≤ (d+1)*(n+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  exact h.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) _)
    (Nat.le_pow_clog (by decide : 1<2) _))

theorem pdScale_base (n d : ℕ) :
    n*(bits d+bits n+1) ≤ n*(bits d+1)*(bits n+1) := by
  rw [Nat.mul_assoc n]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem pdScale_capacity (n d : ℕ) :
    n*(bits (d+n)+bits n+1) ≤ 2*n*(bits d+1)*(bits n+1) := by
  have hb := Nat.mul_le_mul_left 2 (pdScale_base n d)
  rw [← Nat.mul_assoc 2 n, ← Nat.mul_assoc 2 (n*_),← Nat.mul_assoc 2 n] at hb
  apply le_trans _ hb
  rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]
  apply Nat.mul_le_mul_left
  have := pdBits_add d n
  omega

theorem pdPacket_price (n d : ℕ) :
    packetInScale n d ≤ n*(bits d+1)*(bits n+1)^3 := by
  rw [packetInScale,show (bits n+1)^3 = (bits n+1)*(bits n+1)^2 by ring,
    ← Nat.mul_assoc (n*(bits d+1))]
  exact Nat.mul_le_mul_right _ (pdScale_base n d)

theorem pdPacket_capacity (n d : ℕ) :
    packetInScale n (d+n) ≤ 2*n*(bits d+1)*(bits n+1)^3 := by
  rw [packetInScale,show (bits n+1)^3 = (bits n+1)*(bits n+1)^2 by ring,
    ← Nat.mul_assoc (2*n*(bits d+1))]
  exact Nat.mul_le_mul_right _ (pdScale_capacity n d)

theorem rfDecoder_sharp (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d) (C : Circuit N) :
    rfDecoderWidth n d N + (rfDecoder hn C).length ≤
      N+C.length + 36000*n*(bits d+1)*(bits n+1)^3 := by
  refine (rfDecoder_packet hn hn₂ hd₂ C).trans (Nat.add_le_add_left ?_ _)
  exact (Nat.mul_le_mul_left 36000 (pdPacket_price n d)).trans_eq (by ring)

theorem rfDecoder_capacity (hn : rfPrefixSpan n (d+n) ≤ N) (hn₂ : 2≤n) (C : Circuit N) :
    rfDecoderWidth n (d+n) N + (rfDecoder hn C).length ≤
      N+C.length + 72000*n*(bits d+1)*(bits n+1)^3 := by
  refine (rfDecoder_packet hn hn₂ (by omega) C).trans (Nat.add_le_add_left ?_ _)
  exact (Nat.mul_le_mul_left 36000 (pdPacket_capacity n d)).trans_eq (by ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Rack
section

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
    Fast (fun q => psRack (n' q) (a' q) (w' q) (e' q)) :=
  nplus (nprod hm (nplus (nplus (nplus ha hb) (fast_const 1)) he)) ha
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Spin
section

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
    run (widen hn (codec F G)) (basisPad N x) = basisPad N z := by
  have hx := (Nat.le_add_right ..).trans (bridgeSpan F G)
  have hy := (Nat.le_add_left ..).trans (bridgeSpan F G)
  apply widen_padded hn hx hy
  rw [basisPad_eq hx,basisPad_eq hy]
  exact codec_run hf hg

def psNeeded (F : BinaryMap n w) (p : ℕ) := n+n+w+F.count+8+positiveCoinWidth w p

theorem psPre_fit (hn : 0<n) (hf : psNeeded F p≤N) :
    bridgeRoom (psPre hn F) (BinaryMap.fst hn w) ≤ N := by
  change n+(n+w)+(0+F.count)+0+3≤N
  unfold psNeeded at hf
  omega

theorem psPost_fit (hn : 0<n) (hf : psNeeded F p≤N) :
    bridgeRoom (psPost hn F) (psReverse hn w) ≤ N := by
  change n+1+(n+(w+1))+(0+((0+F.count)+(0+1)))+(0+((0+0)+1))+3 ≤ N
  unfold psNeeded at hf
  omega

theorem psCoin_fit (hf : psNeeded F p≤N) : n+positiveCoinWidth w p ≤ N := by
  unfold psNeeded at hf
  omega

def psSpin (hn : 0<n) (hf : psNeeded F p≤N) :=
  widen (psPre_fit hn hf) (codec _ _) ++
  widen (psCoin_fit hf) (carry n (positiveCoin w p)) ++
  dagger (widen (psPost_fit hn hf) (codec _ _))

theorem ComputesBits.single {x : Bits n} {u v : Bits w} (hu : ComputesBits F x u)
    (hv : ComputesBits F x v) : u=v := by
  obtain ⟨ha,hr⟩ := sampleTape_run x F.safe
  funext i
  exact (hu _ ha hr i).symm.trans (hv _ ha hr i)

theorem psAxis (F : BinaryMap n w) (p : ℕ) :
    ∃ A : Bits n → BlockFlow (positiveCoinWidth w p),
    (∀ x, (A x).Implements (positiveCoin w p) ((2:ℝ)^p)⁻¹) ∧
    ∀ x (y : BitVec w), ComputesBits F x (code y) →
    (A x).step (basisPad (positiveCoinWidth w p) (code y)) (pcTarget (positiveCoinWidth w p) y) := by
  suffices ∀ x, ∃ R : BlockFlow (positiveCoinWidth w p),
      R.Implements (positiveCoin w p) ((2:ℝ)^p)⁻¹ ∧ ∀ y : BitVec w, ComputesBits F x (code y) →
      R.step (basisPad (positiveCoinWidth w p) (code y)) (pcTarget (positiveCoinWidth w p) y) by
    choose A ha hr using this
    exact ⟨A,ha,hr⟩
  intro x
  by_cases h : ∃ y : BitVec w, ComputesBits F x (code y)
  · obtain ⟨y,hy⟩ := h
    have hx := pcInput_norm (N:=positiveCoinWidth w p) (code y)
    have hz := pcTarget_norm (positiveCoin_fit w p) y
    refine ⟨_,BlockFlow.axis_ok hx hz (positiveCoin_error y p),?_⟩
    intro v hv
    have he : y=v := BitCircuit.Encoding.inj (hy.single hv)
    subst v
    exact BlockFlow.axis_step hx hz
  exact ⟨_,(BlockFlow.strict_ok _).mono (by positivity),fun v hv => (h ⟨v,hv⟩).elim⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Price Channel
section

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
    (rfSignal n a p).length ≤ (24*rfPriceConstant+180)*rfScale n a p := by
  obtain ⟨h₁,_,h₃,h₄⟩ := rfScale_bounds hn a p
  have he : rfTestPrice n (rfPrecision a p) ≤ rfPriceConstant*rfScale n a p := rfPrice_bound hn _
  have hd := (draw_cost (rfControl n a p) a p).trans h₃
  have hm : (mirrorPair (rfMirrorBound n a p)).length ≤
      24*2 + rfLoad n a p + 2*rfLoad n a p := mirrorPair_fee _
  have hk : (kick (rfTest n a p)).length ≤ 24*(2+rfTestPrice n (rfPrecision a p))+5 := kick_cost _
  unfold rfSignalRoom
  simp only [rfSignal,rfCalibrated,rfSampled,rfSignedMirror,List.length_append,widen_length,
    SchurControl.length,List.length_singleton,dagger_cost]
  rw [Nat.add_mul,Nat.mul_assoc 24]
  omega

theorem rfChannelRoom_cost (hn : 0<n) (a p : ℕ) :
    rfChannelRoom n a p ≤ rfChannelConstant*rfScale n a p := by
  obtain ⟨h₁,_,_,_⟩ := rfScale_bounds hn a p
  have he := rfSignalRoom_cost hn a p
  unfold rfChannelRoom vacuumWork trailing rfChannelConstant
  rw [Nat.mul_assoc 300]
  have h₂ : rfScale n a p ≤ (rfPriceConstant+40)*rfScale n a p :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem rfChannel_cost (hn : 0<n) (a p : ℕ) :
    (rfChannel n a p).length ≤ rfChannelConstant*2^a*rfScale n a p := by
  have hs := rfSignal_cost hn a p
  have ht := vacuum_fee (rfTagBound n a p)
  have hu := rfSignalRoom_cost hn a p
  have hb := boost_cost hs ht ht (2^a)
  apply hb.trans
  have h₁ := (rfScale_bounds hn a p).1
  have h₂ : 1 ≤ 2^a := Nat.one_le_pow a 2 (by decide)
  have h₃ : 2^a ≤ 2^a * rfScale n a p := Nat.le_mul_of_pos_right _ h₁
  have h₄ : 2*2^a+1 ≤ 3*2^a := by omega
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ h₄) (Nat.mul_le_mul_left (2^a)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hu) _)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hu) _)) _)))).trans
  unfold rfChannelConstant
  linarith only [h₂,h₃,Nat.zero_le (rfPriceConstant*2^a*rfScale n a p)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle One
section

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
    pvAfter r (A++B) = pvAfter r A ++ pvAfter r B := List.map_append
theorem pvBefore_append (r : ℕ) (A B : Circuit n) :
    pvBefore r (A++B) = pvBefore r A ++ pvBefore r B := List.map_append

theorem pvAfter_length (r : ℕ) (A : Circuit n) : (pvAfter r A).length = A.length :=
  widen_length _ _
theorem pvBefore_length (r : ℕ) (A : Circuit n) : (pvBefore r A).length = A.length :=
  widen_length _ _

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
    pvTie A B = pvAfter m A ++ pvBefore n B := rfl

theorem pvWeave_split (P : Circuit n) (X : Circuit m) (Q : Circuit k) (R : Circuit t) (S : Circuit p) :
    pvTie P (pvTie (pvTie (pvTie X Q) R) S) =
      pvAfter (m+k+t+p) P ++
      (pvBefore n (pvAfter p (pvAfter t (pvAfter k X))) ++
        pvBefore n (pvTie (pvTie (pvBefore m Q) R) S)) := by
  simp only [pvTie_out,pvAfter_append,pvBefore_append,List.append_assoc]

theorem pvWhole_split (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    pvWhole hn hd q c C = pvPrelude hn hd q b N ++
      (pvOne d q N c ++ pvEpilogue hn hd q b C) := by
  have he := pvWeave_split (pvFront hn hd q) (pvMiddle d c) (pvRoute n d)
    (pvDecode n C) (pvClean hn hd)
  exact he

theorem pvDagger_append (A B : Circuit n) :
    dagger (A++B) = dagger B ++ dagger A := by
  rw [dagger,List.reverse_append,List.map_append]
  rfl

theorem pvWhole_split_reverse (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    dagger (pvWhole hn hd q c C) = dagger (pvEpilogue hn hd q b C) ++
      dagger (pvOne d q N c) ++ dagger (pvPrelude hn hd q b N) := by
  rw [pvWhole_split,pvDagger_append,pvDagger_append]

theorem pvOne_length (d q N : ℕ) (c : Circuit (W n+b)) : (pvOne d q N c).length = c.length := by
  rw [pvOne,pvBefore_length,pvAfter_length,pvAfter_length,pvAfter_length,pvMiddle_length]

theorem pvWhole_length (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    (pvWhole hn hd q c C).length = c.length +
      ((pvPrelude hn hd q b N).length + (pvEpilogue hn hd q b C).length) := by
  rw [pvWhole_split,List.length_append,List.length_append,pvOne_length,Nat.add_left_comm]

end FourierSchur.SmallUniform

end
end

-- Main Readout Generated
section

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

theorem allowance_poly : IsPolynomial allowance :=
  (const coefficient).mul (((((const 2).mul ElementarySize.index).add (const 4)).add (const 1)).pow 6)

theorem cap_bound (q : ℕ) :
    MainHorner.cap backend (by decide : 0<1) (span_pos q) ≤ allowance q := by
  have hc := MainHorner.cap_estimate backend exponent (by decide : 0<1) (span_pos q)
  have hs : Nat.clog 2 1 = 0 := by decide
  rw [hs,Nat.cast_one,Real.one_rpow,mul_one,Nat.cast_zero,add_zero] at hc
  have he : (30+backend.K) ≤ (coefficient:ℝ) := Nat.le_ceil _
  unfold allowance
  exact_mod_cast hc.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem execute_fee (hq : 1 ≤ q) (j : Fin b) :
    (execute q j).length ≤ 12*(budget q+budget q) + CountGate.size q + 2*CountGate.size q := by
  rw [execute,dif_pos (show 0<q from hq),cast_length (align hq j)]
  exact codec_fee (pass hq j false) (pass hq j true)

theorem execute_bound : ∃ P, IsPolynomial P ∧ ∀ q b (j : Fin b), 1≤q →
    aux q ≤ P q ∧ (execute q j).length ≤ P q := by
  refine ⟨fun q => 2000*(allowance q+q+1),
    (const 2000).mul ((allowance_poly.add ElementarySize.index).add (const 1)),?_⟩
  intro q b j hq
  have h := execute_fee hq j
  have hh := cap_bound q
  change aux q ≤ 2000*(allowance q+q+1) ∧ (execute q j).length ≤ 2000*(allowance q+q+1)
  unfold aux budget CountGate.size
  unfold budget CountGate.size at h
  omega

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Accum Source
section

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

theorem psData_injective : Function.Injective (decodeData (n:=n) (d:=d)) := by
  intro J J' he
  unfold decodeData at he
  exact RefineCode.data_injective _ _ (congrArg Packed.data (BitCircuit.Encoding.inj he))

theorem psSource_injective :
    Function.Injective (fun p : Tableau n d × Keys n h => psSource p.1 p.2) := by
  intro p q he
  obtain ⟨ha,hb⟩ := COneCoherent.join_inj he
  exact Prod.ext (psData_injective ha) (psKeys_injective hb)

theorem psSource_zero (J : Tableau n d) (K : Keys n 0) (N : ℕ) :
    basisPad N (psSource J K) = basisPad N (decodeData J) := by
  unfold basisPad
  apply congrArg ket
  funext i
  by_cases hi : i.val < compactCellsSize n d
  · have hu : i.val < compactCellsSize n d+n*0 := by omega
    rw [Reach.zeroFill,dif_pos hu,Reach.zeroFill,dif_pos hi]
    exact NandCompiler.join_left (decodeData J) (psKeys K) ⟨i.val,hi⟩
  · have hu : ¬ i.val < compactCellsSize n d+n*0 := by omega
    rw [Reach.zeroFill,dif_neg hu,Reach.zeroFill,dif_neg hi]

def psAccumState (N h : ℕ) (c : Bool) (J : Tableau n d) : Space N :=
  ∑ K : Keys n h, (Real.sqrt (RefineKeys.weight (psOrderSites c J) K):ℂ) • basisPad N (psSource J K)

theorem psAccum_zero (N : ℕ) (c : Bool) (J : Tableau n d) :
    psAccumState N 0 c J = basisPad N (decodeData J) := by
  simp only [psAccumState,RefineKeys.weight_zero,Real.sqrt_one,Complex.ofReal_one,one_smul,
    psSource_zero]
  simp [Keys]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Dock
section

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

theorem pad_self (x : Bits n) : basisPad n x = ket x := by
  apply congrArg ket
  funext i
  exact dif_pos i.isLt

theorem pad_more (hn : n ≤ m) (hm : m ≤ N) (x : Bits n) :
    ReachPad hm (basisPad m x) = basisPad N x := by
  rw [basisPad_eq hn,ReachPad_comp,basisPad_eq (hn.trans hm)]

theorem pad_extend (x : Bits a) (m : ℕ) :
    basisPad (a+m) x = ket (join x (zeros m)) := by
  rw [basisPad_eq (Nat.le_add_right a m),ReachPad_add,NandCompiler.clean_ket]

theorem dock_layout (h : a ≤ N) (x : Bits a) (y : Bits w) :
    slot (flat N w) y (basisPad N x) =
    basisPad (N+w) (join x (join (zeros (N-a)) y)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,pad_extend,slot_ket,← basisPad_assoc,pad_self]
  rfl

theorem dock_range (h : a < N) (w : ℕ) : a+(N-a+w) ≤ N+w := by omega

def dock (h : a < N) (w : ℕ) : Circuit (N+w) :=
  widen (dock_range h w) (SchurControl.carry a (shift (N-a) w))

theorem dock_run (h : a < N) (x : Bits a) (y : Bits w) :
    run (dock h w) (slot (flat N w) y (basisPad N x)) =
      basisPad (N+w) (join x y) := by
  rw [dock_layout h.le]
  apply carryWiden_run (shift (N-a) w) (dock_range h w) _ _ _ le_rfl (Nat.le_add_left ..)
  rw [← basisPad_eq le_rfl,pad_self]
  have hh := shift_run (Nat.sub_pos_of_lt h) (ket y)
  rw [slot_ket,pack_turn] at hh
  exact hh

theorem undock_run (h : a < N) (x : Bits a) (y : Bits w) :
    run (dagger (dock h w)) (basisPad (N+w) (join x y)) =
      slot (flat N w) y (basisPad N x) :=
  undo_action (dock_run h x y)

theorem dock_length (h : a < N) (w : ℕ) : (dock h w).length = w := by
  rw [dock,widen_length,SchurControl.length]
  exact pull_length (Nat.sub_pos_of_lt h) le_rfl

theorem dock_print (hf : Fast f) (hg : Fast g) (he : Fast e) (h : ∀ q, f q < g q) :
    Uniform parameters (fun q => g q+e q) (fun q => dock (h q) (e q)) :=
  widen_uniform (carry_uniform (uniform_shift
    (EffectiveLibraryBinary.nat_sub.comp (hg.pair hf)) he (fun q => Nat.sub_pos_of_lt (h q))) hf)
    (nplus hg he) (fun q => dock_range (h q) (e q))

theorem flat_print {C : ∀ q, Circuit (g q)} (hf : Fast f) (hg : Fast g)
    (hc : Uniform parameters g C) :
    Uniform parameters (fun q => g q+f q) (fun q => place (flat (g q) (f q)) (C q)) := by
  have hu := (nplus hg hf).apply (u:=Prod.fst) (binary_k C)
  exact uniform_place (u:=fun q => g q + f q) (a:=f) hc (fun q => flat (g q) (f q))
    (fun q => g q + f q) (fun _ j => j) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)
    (TMPlaceCore.fast_unsigned.apply hu) hu

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Key
section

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

theorem flagFits (b : Bool) : b.toNat < 2^1 := by cases b <;> decide

def jobs (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    RoutingRecord.Data (psKeyWidth n d h) (psPayloadWidth n) n :=
  fun i => (key (psOrderSites c J) K i, ⟨field 1 (psRow c J i).val (Z i).toNat,
    field_bound (decodeCoord_fits _) (flagFits _)⟩)

theorem key_mono (P : Sites n d) (K : Keys n h) :
    StrictMono (key P K ∘ RefineCode.order P K) := by
  intro i j hij
  have hp := RefineCode.priority_mono P K hij
  apply field_lt (decodeCoord_fits _)
  rcases Prod.Lex.lt_iff.mp hp with h|⟨ha,h⟩
  · exact Or.inl (field_lt (K _).isLt (Or.inl h))
  rcases Prod.Lex.lt_iff.mp h with h|⟨hb,h⟩
  · exact Or.inl (field_lt (K _).isLt (Or.inr ⟨congrArg Fin.val ha,h⟩))
  · exact Or.inr ⟨congrArg₂ (field _) (congrArg Fin.val ha) (congrArg Fin.val hb),h⟩

theorem sorted (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    {σ : Equiv.Perm (Fin n)}
    (ho : ∀ i j, i≤j → (jobs c J K Z (σ i)).1 ≤ (jobs c J K Z (σ j)).1) :
    σ = RefineCode.order (psOrderSites c J) K := by
  let P := psOrderSites c J
  have ht := key_mono P K
  have h := Tuple.unique_monotone (f:=key P K) (σ:=σ) (fun _ _ hij => ho _ _ hij) ht.monotone
  ext i
  have e := ht.injective (a₁:= (RefineCode.order P K).symm (σ i)) (a₂:=i)
    (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h i)
  exact congrArg Fin.val (((RefineCode.order P K).symm_apply_eq).mp e)

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Ports Core
section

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
    rfPrefixSpan n d+n*w+stripLookupFee n d w+3 ≤ rfPortsWidth n d w := by
  unfold rfPortsWidth rfSwapWidth rfSwapSpan
  omega

theorem rfPorts_swap (n d w : ℕ) : rfSwapWidth n d w ≤ rfPortsWidth n d w :=
  Nat.le_add_right _ _

theorem rfPorts_fit (n d w : ℕ) :
    rfPrefixSpan n d+(n*w+bits n) ≤ rfPortsWidth n d w :=
  (rfSwap_fit n d w).trans (rfPorts_swap n d w)

theorem rfPorts_in (n d w : ℕ) : rfPrefixSpan n d ≤ rfPortsWidth n d w :=
  (Nat.le_add_right _ _).trans (rfPorts_fit n d w)

def rfPorts (n d w k : ℕ) (hk : k<n) (hw : 0<w) : Circuit (rfPortsWidth n d w) :=
  mapEmit (stripLookup n d w k (Nat.zero_lt_of_lt hk) hw) (rfPorts_lookup n d w) ++
    widen (rfPorts_swap n d w) (rfSwapWord n d w k hk)

theorem rfPortsWidth_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => rfPortsWidth (f q) (g q) (e q)) :=
  nplus (rfSwapWidth_fast hf hg he) (stripLookupFee_fast hf hg he)

theorem rfPorts_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hi : Fast h)
    (hk : ∀ q, h q<f q) (hw : ∀ q, 0<e q) :
    Uniform parameters (fun q => rfPortsWidth (f q) (g q) (e q))
      (fun q => rfPorts (f q) (g q) (e q) (h q) (hk q) (hw q)) :=
  TMAdjoint.uniform_append
    (stripLookup_emit_print hf hg he hi (fun q => Nat.zero_lt_of_lt (hk q)) hw
      (rfPortsWidth_fast hf hg he) (fun _ => rfPorts_lookup _ _ _))
    (widen_uniform (rfSwapWord_print hf hg he hi hk) (rfPortsWidth_fast hf hg he)
      (fun _ => rfPorts_swap _ _ _))

theorem rfPorts_relocate (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    run (widen (rfPorts_swap n d w) (rfSwapWord n d w k hk))
      (basisPad (rfPortsWidth n d w) (join x y)) =
    basisPad (rfPortsWidth n d w) (join (rfMasked n d k x) (join y (rfSelected n d k x))) := by
  have hu := rfSwapWord_run hk x y
  have hb := rfSwap_fit n d w
  have ha : rfPrefixSpan n d+n*w ≤ rfSwapWidth n d w := by omega
  rw [basisPad_eq ha,basisPad_eq hb] at hu
  rw [basisPad_eq (ha.trans (rfPorts_swap n d w)),basisPad_eq (rfPorts_fit n d w)]
  exact widen_action (rfPorts_swap n d w) ha hb _ _ hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Rate
section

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
    bits n+bits q+1 ≤ psClock n q := by unfold psClock;omega

theorem psClock_time (n q : ℕ) : bits n+1 ≤ psClock n q := by
  exact (show bits n+1 ≤ bits n+bits q+1 by omega).trans (psClock_dominates n q)

theorem psClock_expanded (n d q : ℕ) :
    bits (d+n)+1 ≤ (bits d+1)*psClock n q := by
  apply le_trans _ (Nat.mul_le_mul_left _ (psClock_time n q))
  have := pdBits_add d n
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem psClock_enlarge (f : ℕ → ℕ) (n d q : ℕ) :
    n*(bits (d+n)+1)*f (psClock n q) ≤
      n*(bits d+1)*(psClock n q*f (psClock n q)) := by
  rw [← Nat.mul_assoc (n*_),Nat.mul_assoc n (bits d+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (psClock_expanded n d q))

theorem psClock_cost_real {F : ℕ} {x : ℝ} (hd : 2≤d) (h : (F:ℝ) ≤ x) :
    ((n*(bits d+1)*F:ℕ):ℝ) ≤ 3*(n:ℝ)*GateBounds.bits d*x := by
  have he : ((n*(bits d+1):ℕ):ℝ) ≤ 3*(n:ℝ)*GateBounds.bits d := by
    exact_mod_cast ((Nat.mul_le_mul_left n (psClock_alphabet hd)).trans_eq (by ring :
      n*(3*GateBounds.bits d) = 3*n*GateBounds.bits d))
  rw [Nat.cast_mul]
  exact mul_le_mul he h (by positivity) (by positivity)

theorem psClock_schur_rate (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((n*(bits d+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_polynomial hf
  refine ⟨s,3*K,by positivity,?_⟩
  intro n d q ε hn hd he hu hq
  exact (psClock_cost_real (n:=n) hd (h n q ε hn he hu hq)).trans_eq (by ring)

theorem psClock_padded_rate (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((n*(bits (d+n)+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_rate (ElementarySize.index.mul hf)
  refine ⟨s,K,hK,?_⟩
  intro n d q ε hn hd he hu hq
  exact (Nat.cast_le.mpr (psClock_enlarge f n d (6*q))).trans (h n d q ε hn hd he hu hq)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Decoder Cost
section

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
    cosetFrontScale n d q ≤ n*(bits d+1)*(bits n+bits q+1)^5 := by
  rw [cosetFrontScale,pow_succ' _ 4,← Nat.mul_assoc (n*(bits d+1))]
  exact Nat.mul_le_mul_right _ ((pdScale_base n d).trans
    (Nat.mul_le_mul_left _ (show bits n+1≤bits n+bits q+1 by omega)))

theorem cosetFrontScale_capacity (n d q : ℕ) :
    cosetFrontScale n (d+n) q ≤ 2*n*(bits d+1)*(bits n+bits q+1)^5 := by
  rw [cosetFrontScale,pow_succ' _ 4,← Nat.mul_assoc (2*n*(bits d+1))]
  exact Nat.mul_le_mul_right _ ((pdScale_capacity n d).trans
    (Nat.mul_le_mul_left _ (show bits n+1≤bits n+bits q+1 by omega)))

theorem cosetFront_sharp (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    cosetFrontWidth n d q + (cosetFront n d q).length ≤
      163000000*n*(bits d+1)*(bits n+bits q+1)^5 := by
  have he := cosetFront_additive hn hd q
  obtain ⟨ha,hb⟩ := cosetFront_scales n d q
  have ht : cosetFrontWidth n d q + (cosetFront n d q).length ≤
      163000000*cosetFrontScale n d q := by omega
  exact ht.trans ((Nat.mul_le_mul_left 163000000 (cosetFrontScale_sharp n d q)).trans_eq (by ring))

theorem pvFront_sharp (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvFrontWidth n d q + (pvFront hn hd q).length ≤
      326000000*n*(bits d+1)*(bits n+bits q+1)^5 :=
  (pvFront_bound hn hd q).trans ((Nat.mul_le_mul_left 163000000
    (cosetFrontScale_capacity n d q)).trans_eq (by ring))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Ports
section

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
    Reads v (interleave b P) (pack s) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin m × Fin b ≃ Fin (m*b)).surjective i
  change v (interleave b P (l.val+b*j.val)) = _
  rw [Nat.add_comm,interleave_position P j.val l.val l.isLt,h j l]
  exact (SchurCode.pack_bit s j l).symm

theorem atRow (hx : AtBits v 0 (pack s)) (i : Fin m) :
    AtBits v (b*i.val) (s i) := by
  intro j
  have h := hx (finProdFinEquiv (i,j))
  change v (0+(j.val+b*i.val)) = _ at h
  rwa [Nat.zero_add,Nat.add_comm,SchurCode.pack_bit] at h

def placeRow (n a b : ℕ) (X : ℕ → ℕ) (i : ℕ) :=
  joinAt (a+b+1)
    (joinAt (a+b)
      (joinAt a (fun _ => n) (wordAt 0 b i))
      (fun _ => X i))
    (fun _ => n)

def placeAll (n m a b e : ℕ) (X : ℕ → ℕ) :=
  joinAt (m*(a+b+1+e)) (interleave (a+b+1+e) (placeRow n a b X)) (fun _ => n)

theorem placeAll_safe (hs : m*b ≤ n) (hf : Accepts (n+1) m X) (a e : ℕ) :
    Accepts (n+1) (psRack m a b e) (placeAll n m a b e X) := by
  apply join_safe _ (fun _ _ => Nat.lt_succ_self _)
  apply interleave_safe
  intro i hi
  have h := wordAt_before 0 m b i hi
  rw [Nat.zero_add] at h
  exact join_safe (join_safe (join_safe (fun _ _ => Nat.lt_succ_self _)
    (h.weaken (Nat.le_succ_of_le hs))) (fun _ _ => hf _ hi))
    (fun _ _ => Nat.lt_succ_self _)

theorem placeAll_read {z : Bits m} (a e : ℕ) (hx : AtBits v 0 (pack s)) (hz : Reads v X z)
    (hn : v n = false) :
    Reads v (placeAll n m a b e X) (psRackBits a e s z) := by
  have h (d : ℕ) : Reads v (fun _ => n) (zeros d) := fun _ => hn
  apply Reads.joined _ (h a)
  apply collect
  intro i
  have hu : Reads v (wordAt 0 b i.val) (s i) := by
    intro j
    rw [wordAt,Nat.zero_add]
    exact atRow hx i j
  have hv : Reads v (fun _ => X i.val) (psFlag (z i)) := fun _ => hz i
  exact (((h a).joined hu).joined hv).joined (h e)

theorem placeAll_fast (hn : Fast f) (hm : Fast m') (ha : Fast a') (hb : Fast b')
    (he : Fast e') (hx : TableBits S) :
    TableBits (fun q => placeAll (f q) (m' q) (a' q) (b' q) (e' q) (S q)) := by
  have hi := nplus ha hb
  have hj := nplus hi (fast_const 1)
  have hu := nplus hj he
  have hh : TableBits (fun q _ => f q) := fun {_} _ => hn
  have hp : BinaryBank (fun q => placeRow (f q) (a' q) (b' q) (S q)) := by
    intro i h j hj'
    have hs : TableBits (fun q _ => S q (i q)) := fun {_} _ => hx h
    exact joinAt_fast hj (joinAt_fast hi (joinAt_fast ha hh
      (wordAt_fast (fast_const 0) hb h)) hs) hh hj'
  intro i hi'
  exact joinAt_fast (A:=fun q => interleave (a' q+b' q+1+e' q)
    (placeRow (f q) (a' q) (b' q) (S q))) (B:=fun q _ => f q) (nprod hm hu) (interleave_fast hu hp) hh hi'

end PositiveRoute

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Spin Action
section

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
    pcTarget N y = ∑ f : Bool, psAmp y f • basisPad N (pcLabel y (!f)) := by
  simp only [pcTarget,psAmp,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  exact add_comm _ _

theorem psSpin_ok {F : BinaryMap n w} (hn : 0<n) (hf : psNeeded F p≤N) :
    ∃ R : BlockFlow N, R.Implements (psSpin hn hf) ((2:ℝ)^p)⁻¹ ∧
      ∀ x (y : BitVec w), ComputesBits F x (code y) →
      R.step (basisPad N x)
        (∑ f : Bool, psAmp y f • basisPad N (join x (psFlag f))) := by
  obtain ⟨A,ha,ht⟩ := psAxis F p
  let e := turn (flat n (positiveCoinWidth w p))
  have he := BlockFlow.parallel_ok ha (by positivity) e
  let u := widen (psPre_fit hn hf) (codec _ _)
  let v := widen (psPost_fit hn hf) (codec _ _)
  have hu := psCoin_fit hf
  refine ⟨_,(he.lift hu).convert u v,?_⟩
  intro x y h
  change ((BlockFlow.parallel A e).lift hu).step (run u _) (run v _)
  have hx : run u (basisPad N x) = basisPad N (join x (code y)) :=
    psCodec_run (psPre_fit hn hf) ((psSame_run hn x).pair h) (ComputesBits.fst hn _ _)
  have hy (f : Bool) : run v (basisPad N (join x (psFlag f))) =
      basisPad N (join x (pcLabel y (!f))) :=
    psCodec_run (psPost_fit hn hf) (psPost_run hn h f) (psReverse_run hn x y f)

  have hs := BlockFlow.parallel_step e x (ht x y h)
  simp only [psTarget_swap,e,map_sum,map_smul,BlockFlow.slot_pad] at hs
  have hw := positiveCoin_fit w p
  have hw₁ : n+w ≤ n+positiveCoinWidth w p := by omega
  have hw₂ : n+(w+1) ≤ n+positiveCoinWidth w p := by omega
  have hs' := BlockFlow.lift_step hu hs
  simp only [basisPad_eq hw₁,basisPad_eq hw₂,map_sum,map_smul,ReachPad_comp] at hs'
  simp only [hx,map_sum,map_smul,hy,basisPad_eq (hw₁.trans hu),basisPad_eq (hw₂.trans hu)]
  exact hs'

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Triple
section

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

theorem pvOpen_encode (x : pvParameter) : pvOpen (pvEncode x) = x := by
  simp [pvOpen,pvEncode]

theorem pvEncode_open (j : ℕ) : pvEncode (pvOpen j) = j := by
  simp [pvOpen,pvEncode]

theorem pvMachine {D : ∀ i, Circuit (l i)} (hD : Uniform parameters l D) :
    Uniform FourierSchur.Uniform.params (fun x => l (pvEncode x)) (fun x => D (pvEncode x)) :=
  uniform_pullback hD pvEncode FourierSchur.Uniform.params id
    EffectiveLibraryScan.poly_id (fun _ _ => rfl)

theorem pvUnpack {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform FourierSchur.Uniform.params w D) :
    Uniform parameters (fun j => w (pvOpen j)) (fun j => D (pvOpen j)) := by
  apply uniform_pullback hD pvOpen parameters id EffectiveLibraryScan.poly_id
  intro j p
  change query parameters (j,p) = query parameters (pvEncode (pvOpen j),p)
  rw [pvEncode_open]

theorem pvReindex {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform FourierSchur.Uniform.params w D)
    (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Uniform parameters (fun j => w (f j,g j,h j)) (fun j => D (f j,g j,h j)) := by
  let z (i : ℕ) : pvParameter := (f i,g i,h i)
  have hz : Fast (fun i => pvEncode (z i)) :=
    TMPair.pair.comp (hf.pair (TMPair.pair.comp (hg.pair hh)))
  refine uniform_pullback hD z parameters
    (fun t => unsigned (pvEncode (z (TMParse.number t))) ++ TMParse.rest t)
    (TMPlaceCore.cat (TMPlaceCore.fast_unsigned.comp (hz.comp TMParse.number_fast))
      TMParse.rest_fast) ?_
  intro i p
  change unsigned (pvEncode (z (TMParse.number (query parameters (i,p))))) ++
    TMParse.rest (query parameters (i,p)) = query parameters (pvEncode (z i),p)
  rw [query_eq,query_eq,TMParse.number_unsigned,TMParse.rest_unsigned]

def pvN (j : ℕ) := max 2 j.unpair.1
def pvD (j : ℕ) := max 2 j.unpair.2.unpair.1
def pvQ (j : ℕ) := max 10 j.unpair.2.unpair.2

theorem pvN_fast : Fast pvN := max_fast (fast_const 2) TMPair.unpair.fst
theorem pvD_fast : Fast pvD := max_fast (fast_const 2) (TMPair.unpair.fst.comp TMPair.unpair.snd)
theorem pvQ_fast : Fast pvQ := max_fast (fast_const 10) (TMPair.unpair.snd.comp TMPair.unpair.snd)
theorem pvN_pos (j : ℕ) : 2 ≤ pvN j := le_max_left _ _
theorem pvD_pos (j : ℕ) : 2 ≤ pvD j := le_max_left _ _
theorem pvQ_pos (j : ℕ) : 10 ≤ pvQ j := le_max_left _ _

def pvAsk (j : ℕ) : pvParameter := (pvN j,pvD j,3*pvQ j)

theorem pvAsk_encode (hn : 2≤n) (hd : 2≤d) (hq : 10≤q) :
    pvAsk (pvEncode (n,d,q)) = (n,d,3*q) := by
  simp [pvAsk,pvEncode,pvN,pvD,pvQ,max_eq_right hn,max_eq_right hd,max_eq_right hq]

theorem pvAsk_print {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform FourierSchur.Uniform.params w D) :
    Uniform parameters (fun j => w (pvAsk j)) (fun j => D (pvAsk j)) :=
  pvReindex hD pvN_fast pvD_fast (nprod (fast_const 3) pvQ_fast)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Accum Step
section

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
        psAccumBranch N c J K := by
  rw [psAccumState,← Equiv.sum_comp (RefineKeys.extend n h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [psAccumBranch,Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (Real.sqrt (RefineKeys.weight (psOrderSites c J) (RefineKeys.append K z)):ℂ) •
    basisPad N (psSource J (RefineKeys.append K z)) = _
  rw [RefineKeys.weight_append,Real.sqrt_mul (RefineKeys.weight_nonneg _ _),Complex.ofReal_mul,
    RefineLists.layer_formula,smul_smul]

theorem psAccum_step {R : BlockFlow N} (c : Bool) (J : Tableau n d)
    (ht : ∀ K : Keys n h, R.step (basisPad N (psSource J K)) (psAccumBranch N c J K)) :
    R.step (psAccumState N h c J) (psAccumState N (h+1) c J) := by
  rw [psAccum_succ]
  exact BlockFlow.weighted (fun K => (Real.sqrt (RefineKeys.weight (psOrderSites c J) K):ℂ)) ht

theorem psAccum_range (c : Bool) (D : ℕ → Circuit N) (t : ℕ)
    (ht : ∀ h < t, ∃ R : BlockFlow N, R.Implements (D h) δ ∧
      ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K)) (psAccumBranch N c J K)) :
    ∃ R : BlockFlow N, R.Implements (rowRange D t) ((t:ℝ)*δ) ∧
      ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N t c J) := by
  induction t with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine ⟨BlockFlow.strict _,BlockFlow.strict_ok _,fun J => ?_⟩
    rw [psAccum_zero]
    rfl
  | succ t ih =>
    obtain ⟨R,hR,hx⟩ := ih (fun h hh => ht h (Nat.lt_succ_of_lt hh))
    obtain ⟨T,hT,hy⟩ := ht t (Nat.lt_succ_self t)
    have hu : rowRange D (t+1) = rowRange D t ++ D t := by
      simp [rowRange,List.range_succ]
    rw [hu,Nat.cast_succ,add_mul,one_mul]
    exact ⟨R.joinStep T,hR.append hT,fun J => ⟨_,hx J,psAccum_step c J (hy J)⟩⟩

end FourierSchur.SmallUniform

end
end
