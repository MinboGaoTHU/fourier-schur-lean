import Reference.Recursion.Twin
import Reference.CollectiveSwaps.Paths
import Reference.RowOperations.RowRecursionPrintJoin

-- Recursive Compiler Matching
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single index set for both rectangular encoders in Algorithm 5.2.
The projections are injective and exhaust the supports on both sides,
even when amplitudes cancel. No restriction on the lower paths. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open RowRecursionBoundary (Live res fit)
open AppendInsert (Source preGood postGood project_at before_support after_support
  match_source join_width join_left join_right)
open RowCut (Words)
open RectShift (front)
open InteractionLayerNext (PortAction)
variable {M r d h v w n : ℕ} {t ε : ℝ}

abbrev Pair (M r d h v : ℕ) :=
  {p : Live M r d v × RowRecursionChild.Live M r (d+h) v //
    AppendInsert.join r d h p.2.val p.1.val}

def left (a : Pair M r d h v) := a.val.1
def right (a : Pair M r d h v) := a.val.2

theorem left_injective : Function.Injective (left (M:=M) (r:=r) (d:=d) (h:=h) (v:=v)) := by sorry

theorem right_injective : Function.Injective (right (M:=M) (r:=r) (d:=d) (h:=h) (v:=v)) := by sorry

def coeff (t : ℝ) (ψ : Words (Source M r d h w)) (a : Pair M r d h v) :=
  preGood M w r d h v t ψ (left a).val

theorem coefficient (ht : 1 < t) (ψ : Words (Source M r d h w)) (a : Pair M r d h v) :
    postGood M w r d h v t ψ (right a).val = coeff t ψ a := by sorry

theorem left_sum (hd : 0 < d) (ht : 1 < t) (ψ : Words (Source M r d h w))
    (F : Live M r d v → Space n) :
    ∑ i, preGood M w r d h v t ψ i.val • F i =
      ∑ a : Pair M r d h v, coeff t ψ a • F (left a) := by sorry

theorem right_sum (hd : 0 < d) (ht : 1 < t) (ψ : Words (Source M r d h w))
    (F : RowRecursionChild.Live M r (d+h) v → Space n) :
    ∑ j, postGood M w r d h v t ψ j.val • F j =
      ∑ a : Pair M r d h v, coeff t ψ a • F (right a) := by sorry

def start (hd : 2 ≤ d) (a : Pair M r d h v) :=
  front (tags (left a)) (column hd 1 (fit (res (left a))))

def finish (hc : 2 ≤ d+h) (a : Pair M r d h v) :=
  front (Tail.badge (right a)) (column hc 1 (RowRecursionChild.res (right a)))

theorem coherent (hd : 2 ≤ d) (hc : 2 ≤ d+h) (ht : 1 < t)
    (ψ : Words (Source M r d h w)) {p : Tail.Body}
    (hgate : PortAction p.2 (start (M:=M) (r:=r) (h:=h) (v:=v) hd) (finish hc) ε) :
    ‖narrow hd 1 t v ψ‖ = ‖Tail.child hc 1 t v ψ‖ ∧
      Maps p (narrow hd 1 t v ψ) (Tail.child hc 1 t v ψ) (ε*‖Tail.child hc 1 t v ψ‖) := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Extract
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read a Fourier record into two uncompressed streams of row indices.
Both streams include the clock. The zeroes after the clock stay zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast)
open RowExtensionPrinter (span packet span_fast)
open FourierCode (coords)
open NandCompiler (join)
open SchurSlice (W)
open BitCircuit (code)
variable {M d k n a : ℕ} {v : ℕ → Bool}

def block (M : ℕ) := span M (M+1)
def pairSize (M : ℕ) := block M + block M
def pair (hk : k≤M) (p : HeckeEncoding.Labels k d) : Bits (pairSize M) :=
  join (entry hk p false) (entry hk p true)
def xy (p : HeckeEncoding.Labels k d) := coords ⟨p.1.val,p.2⟩
def pick (M j : ℕ) := joinAt (bits M) id (interleave (bits M) (fun i => portField M i j))
def halves (M : ℕ) := joinAt (block M) (pick M 0) (pick M 2)

theorem clock_fits (M : ℕ) : bits M ≤ W M := by sorry

theorem pick_safe (M : ℕ) (ha : a<4) : Accepts (W M) (block M) (pick M a) := by sorry

theorem padded_read (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (records hk (xy p)))
    (i : Fin M) (j : Fin 4) (hi : k ≤ i.val) :
    Encodes v (bits M) (portField M i.val j.val) 0 := by sorry

theorem read_time (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (records hk (xy p))) :
    Reads v id (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) := by sorry

theorem pick_read (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (records hk (xy p))) (b : Bool) :
    Reads v (pick M (if b then 2 else 0)) (entry hk p b) := by sorry

def expense (M : ℕ) := count M+count M
def extract (M : ℕ) : WireRule (W M) (pairSize M) (expense M) :=
  ⟨firstPair,halves M,by intro i _; simp [firstPair,permitted,fixedStep],
    (join_safe (pick_safe M (by decide : 0<4)) (pick_safe M (by decide : 2<4))).weaken
      (Nat.le_add_right _ _)⟩

theorem extract_run (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    (extract M).Maps (records hk (xy p)) (pair hk p) := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recompute the two columns from the two streams. There is one rank
scan per tableau, shared by every shape and by all input lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits)
open RowExtensionPrinter (span)
open SchurSlice (W)
open BitCircuit (code)
open FourierCode (fields)
variable {M k d a : ℕ} {v : ℕ → Bool}

def both (M : ℕ) := concatAt (count M) (scan (pairSize M) 0 M)
    (scan (pairSize M+count M) (block M) M)
def select (M i j : ℕ) :=
  if j = 0 then pos 0 M i else if j = 1 then masked (pairSize M) M i else
  if j = 2 then pos (block M) M i else masked (pairSize M+count M) M i
def fieldsAt (M l : ℕ) :=
  if l = 0 then id else select M ((l-1)/4) ((l-1)%4)

theorem both_safe (M : ℕ) : Live (pairSize M) (expense M) (both M) := by sorry

theorem select_safe (M i j : ℕ) (hi : i<M) :
    Accepts (pairSize M+expense M) (bits M) (select M i j) := by sorry

theorem all_safe (M : ℕ) :
    Accepts (pairSize M+expense M) (W M) (interleave (bits M) (fieldsAt M)) := by sorry

def restore (M : ℕ) : WireRule (pairSize M) (W M) (expense M) :=
  ⟨both M,interleave (bits M) (fieldsAt M),both_safe M,all_safe M⟩

theorem row_read (hk : k≤M) (p : HeckeEncoding.Labels k d) (b : Bool) (hx : AtBits v a (entry hk p b))
    (i : Fin M) :
    Encodes v (bits M) (pos a M i.val) (letters hk p b i).val := by sorry

theorem selection (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (pair hk p))
    (hr : Runs (pairSize M) (expense M) (both M) v) (i : Fin M) (j : Fin 4) :
    Encodes v (bits M) (select M i.val j.val)
      (fields (recordFrame hk (xy p)) (finProdFinEquiv (i,j)).succ).val := by sorry

theorem restore_run (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    (restore M).Maps (pair hk p) (records hk (xy p)) := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Streams
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The path conversion acts on the actual Fourier packet. The same
bridge extracts the two streams and recomputes both columns to clear
the input register, including on the empty path. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open SchurSlice (W)
open NandCompiler (ket)
open CutWidthProjection (Inputs)
variable {M k d w : ℕ}

def budget (M : ℕ) := 24*expense M+W M+2*pairSize M
def area (M : ℕ) := W M+pairSize M+expense M+1
theorem packet_fits (M : ℕ) : W M ≤ area M := by sorry

theorem streams_fit (M : ℕ) : pairSize M ≤ area M := by sorry

theorem nonempty (hm : 1 ≤ M) : 0 < pairSize M := by sorry

def convert (hm : 1 ≤ M) : Circuit (area M) :=
  wireBridge (extract M) (restore M) (Frames.pos hm) (nonempty hm) (Nat.lt_succ_self _)

theorem length (hm : 1 ≤ M) : (convert hm).length ≤ budget M := by sorry

theorem exact_pair (hm : 1 ≤ M) (hk : k ≤ M) (p : HeckeEncoding.Labels k d) :
    run (convert hm) (ReachPad (packet_fits M) (ket (records hk (xy p)))) =
      ReachPad (streams_fit M) (ket (pair hk p)) := by sorry

theorem actual (hm : 1 ≤ M) (q : Inputs M d w) :
    run (convert hm) (ReachPad (packet_fits M) (ket (RectEncoder.input (AppendPort.label q)))) =
      ReachPad (streams_fit M) (ket (pair (Nat.le_of_lt_succ q.1.isLt) q.2.val)) := by sorry

theorem to_path (hm : 1 ≤ M) (hd : d≤2*M) (hk : k≤M) (p : HeckeEncoding.Labels k d) (b : Bool) :
    run (RowExtensionPrinter.converter hm (show M+1 ≤ 2*M+1 by omega) 0 (M+1))
      (ReachPad (RowExtensionPrinter.first M (M+1)) (ket (entry hk p b))) =
    ReachPad (RowExtensionPrinter.second M (M+1)) (ket (RowExtensionPrinter.packet
      ⟨k,Nat.lt_succ_of_le hk⟩ (AppendRoute.path M p b))) := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Streams TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary random access to both streams, including the rank scans
and their adjoints. No tableau is a classical parameter of the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq nat_sub)
open RowRecursionPrint (bits bits_fast)
open RowExtensionPrinter (span_fast)
open InteractionLayerNext (Printed)
variable {L I J : ℕ → ℕ}

theorem block_fast (m : Fast L) : Fast (fun q => block (L q)) := by sorry

theorem pairSize_fast (m : Fast L) : Fast (fun q => pairSize (L q)) := by sorry

theorem expense_fast (m : Fast L) : Fast (fun q => expense (L q)) := by sorry

theorem area_fast (m : Fast L) : Fast (fun q => area (L q)) := by sorry

theorem pick_fast (m : Fast L) (j : Fast J) : TableBits (fun q => pick (L q) (J q)) := by sorry

theorem halves_fast (m : Fast L) : TableBits (fun q => halves (L q)) := by sorry

theorem both_fast (m : Fast L) : TableRows (fun q => both (L q)) := by sorry

theorem select_fast (m : Fast L) (i : Fast I) (j : Fast J) :
    TableBits (fun q => select (L q) (I q) (J q)) := by sorry

theorem fields_fast (m : Fast L) : BinaryBank (fun q => fieldsAt (L q)) := by sorry

theorem print (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => area (L q)) (fun q => convert (hm q)) := by sorry

theorem printed (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => ⟨area (L q),convert (hm q)⟩) := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Streams Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both rank scans have linear cost up to the same cubic logarithm
as the alphabet separator. The bound includes all wires on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform OriginalAlphabet
open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance stable_bound)
open SchurSlice (W)
variable {M : ℕ}

theorem simple (M : ℕ) : M*(bits M+1) ≤ allowance M := by sorry

theorem scan_charge (hm : 1≤M) : expense M ≤ 480*allowance M := by sorry

theorem charge (hm : 1≤M) :
    (convert hm).length+6*area M ≤ 15000*allowance M := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end
