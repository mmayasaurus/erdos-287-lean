import XingUpperHalfDoubleBudget
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287

/-- Ordinary-prime doubles enforce an M/log M-sized forbidden-even
set on an upper-half parity baseline. This is a bound on that
particular construction, not on all gap-safe patterns. -/
theorem xing_parity_double_log_budget : ∃ B:ℕ,∀ M≥B,∀ a Y:ℕ,∀ F:Finset ℕ,
    0<Y→3*Y≤M→5*M<12*a→3*a≤2*M→
    Nat.lcmUpto M/xingOddLCM Y∣∑ n∈xingParityBaseline a M F,Nat.lcmUpto M/n →
    (M:ℝ)/24≤(F.card:ℝ)*Real.log M := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/3) (5/12) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 12,?_⟩
  intro M hM a Y F hY hYM ha hA hpass
  obtain ⟨P,hcount,hP⟩:=hB M ((le_max_left _ _).trans hM)
  have hM12:12≤M:=(le_max_right _ _).trans hM
  have hgeom:∀ p∈P,p.Prime∧3≤p∧Y<p∧p<a∧a≤2*p∧2*p≤M∧M<3*p:=by
    intro p hp
    obtain ⟨hpr,hl,hu⟩:=hP p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hu':12*p≤5*M:=by exact_mod_cast (show 12*(p:ℝ)≤5*(M:ℝ) by linarith)
    exact ⟨hpr,by omega,by omega,by omega,by omega,by omega,hl'⟩
  have hc:=xing_upper_half_double_budget a M Y F P (by omega) hY (by omega) hgeom hpass
  have hcr:(P.card:ℝ)≤F.card:=by exact_mod_cast hc
  have hlog:0≤Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
  have ht:=mul_le_mul_of_nonneg_right hcr hlog
  norm_num at hcount
  linarith

#print axioms xing_parity_double_log_budget
end Erdos287
