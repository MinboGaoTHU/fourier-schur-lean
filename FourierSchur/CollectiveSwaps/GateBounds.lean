import FourierSchur.Recursion.MarketExactSwap
import FourierSchur.Recursion.MarketSize
import FourierSchur.Uniformity.PositiveVariableMiddleSplit

-- Recursive Compiler Oracle
section

/-! Corollary I.2. The hypothesis concerns only the primitive retained-time swap
family. The same argument covers p = 2, with no positive exponent gap. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainSwap
open FourierSchur.Uniform (statement generated)
open RecursiveCompiler.Substitution.Listing (uniform_width)

theorem corollary_I_2 {p : ℝ} (hp : 2≤p) (hs : Hypothesis p) : statement Main.data p := by
  obtain ⟨T,K,e,P,g,d,table,ht,h,hb⟩ := supply hp hs
  obtain ⟨C,c,hC,hc,hn⟩ := uniform_width (sub_nonneg.mpr hp) ht h hb
  exact all_generated hp hC hc hn

theorem linear_endpoint (hs : Hypothesis 2) : statement Main.data 2 :=
  corollary_I_2 le_rfl hs

end FourierSchur.MainSwap

end
end
