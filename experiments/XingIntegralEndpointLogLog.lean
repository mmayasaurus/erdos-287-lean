import XingIntegralLogLogMass
import AnchorMaximalEventually
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Transfer the log-log mass defect to the original list problem.
The exceptional endpoint case 2a=M+1 is handled separately by
the full interval's trivial mass bound. -/
theorem xing_counterexample_loglog_lower :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      1+((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(64*Real.log M)≤
        Real.log (M:ℝ)-Real.log (a:ℝ)+(a:ℝ)⁻¹ := by
  obtain ⟨B,hB⟩:=xing_integral_loglog_mass
  refine ⟨max B 8,?_⟩
  intro M hM a ys hx hm
  let xs:=a::ys
  have hg:=hx.2.2.1
  have hpos:∀ n∈xs,0<n:=fun n hn=>by have :=hx.2.1 n hn;omega
  have ha:0<a:=hpos a (by simp [xs])
  have hmin:∀ d∈xs,a≤d:=by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ hd).le
  have hlast:(a::ys)[ys.length]'(by simp)=M:=by
    have hh:=List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax:∀ d∈xs,d≤M:=by
    intro d hd
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hd
    have hh:=gap_index_distance (a::ys) hg j ys.length (by simpa [xs] using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hsum:(∑ n∈xs.toFinset,(1:ℚ)/n)=1:=by
    rw [List.sum_toFinset _ (smallGaps_nodup _ hg)]
    exact (unitSum_one_iff _ hpos).mpr hx.2.2.2
  have hA:xs.toFinset⊆Finset.Icc a M:=fun n hn=>Finset.mem_Icc.mpr ⟨hmin n (by simpa using hn),hmax n (by simpa using hn)⟩
  have hmemb:M∈xs:=hm ▸ List.getLast_mem (by simp [xs])
  have hab:a≤M:=hmin M hmemb
  have hM8:8≤M:=(le_max_right _ _).trans hM
  have hageo:2*a≤M:=by
    by_contra! he
    have hbound:2*a≤M+1:=(counterexample_endpoint_bounds a M ys hx hm).2
    have hMval:M=2*a-1:=by omega
    have ha1:1<a:=by omega
    have hsumR:(∑ n∈xs.toFinset,(n:ℝ)⁻¹)=1:=by
      have h:=congrArg (fun q:ℚ=>(q:ℝ)) hsum
      push_cast at h
      simpa [one_div] using h
    have hle:1≤∑ n∈Finset.Icc a M,(n:ℝ)⁻¹:=hsumR ▸
      Finset.sum_le_sum_of_subset_of_nonneg hA (fun n hn _=>by positivity)
    have hcard:(Finset.Icc a M).card=a:=by rw [Nat.card_Icc];omega
    have hstrict:(∑ n∈Finset.Icc a M,(n:ℝ)⁻¹)<∑ n∈Finset.Icc a M,(a:ℝ)⁻¹:=by
      apply Finset.sum_lt_sum
      · intro n hn
        exact inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      · exact ⟨M,Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,
          inv_strictAnti₀ (by exact_mod_cast ha) (by exact_mod_cast (show a<M by omega))⟩
    rw [Finset.sum_const,hcard,nsmul_eq_mul] at hstrict
    have h1:(a:ℝ)*(a:ℝ)⁻¹=1:=mul_inv_cancel₀ (by positivity)
    linarith
  exact hB M ((le_max_left _ _).trans hM) a xs.toFinset ha hageo hA hsum

#print axioms xing_counterexample_loglog_lower
end
end Erdos287
