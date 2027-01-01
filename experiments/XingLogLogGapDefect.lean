import XingIntegralEndpointLogLog
import GapDefectLower
open scoped BigOperators
namespace Erdos287
/-- Combining the new lower endpoint ratio with the gap-defect
upper ratio gives a uniform second constraint on the count of
unit gaps. It is a necessary condition for a counterexample,
not a contradiction on its own. -/
theorem xing_loglog_gap_defect :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      (gapOneCount (a::ys):ℝ)/M+
        ((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(64*Real.log M)≤1+(a:ℝ)⁻¹ := by
  obtain ⟨B,hB⟩:=xing_counterexample_loglog_lower
  refine ⟨max B 1,?_⟩
  intro M hM a ys hx hm
  let xs:=a::ys
  have ha:0<a:=by have:=hx.2.1 a (by simp);omega
  have hMpos:0<M:=by have h:1≤M:=(le_max_right _ _).trans hM;omega
  have hg:=hx.2.2.1
  have hlast:(a::ys)[ys.length]'(by simp)=M:=by
    have hh:=List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax:∀ d∈xs,d≤M:=by
    intro d hd
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hd
    have hh:=gap_index_distance (a::ys) hg j ys.length (by simpa [xs] using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hpos:∀ d∈xs,0<d:=fun d hd=>by have:=hx.2.1 d hd;omega
  have he:unitSum (a::ys)=1:=(unitSum_one_iff _ hpos).mpr hx.2.2.2
  have hl:=hB M ((le_max_left _ _).trans hM) a ys hx hm
  have hu:=gap_log_defect_telescope a ys ha hg
  rw [hm,he,Rat.cast_one] at hu
  have hc:=gapOneMass_card_lower xs M hMpos hpos hmax
  have hnon:0≤(2:ℝ)/M:=by positivity
  change (gapOneCount (a::ys):ℝ)/M≤gapOneMass (a::ys) at hc
  linarith
#print axioms xing_loglog_gap_defect
end Erdos287
