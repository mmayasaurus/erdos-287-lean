import XingIntegralLogLogCard
import AnchorMaximalEventually
import GapDefectLower
open scoped BigOperators
namespace Erdos287
/-- The original list's double-gap count is exactly its total
omitted sites. This follows by telescoping adjacent gaps. -/
theorem xing_gap_two_count_identity (a:ℕ) (ys:List ℕ)
    (hg:smallGaps (a::ys)):
    (a::ys).getLast (by simp)+gapOneCount (a::ys)=a+2*ys.length := by
  induction ys generalizing a with
  | nil => simp [gapOneCount]
  | cons b zs ih =>
    obtain ⟨hab,hgap,hrest⟩:=hg
    have hh:=ih b hrest
    simp only [List.getLast_cons_cons, List.length_cons, gapOneCount]
    split_ifs <;> omega
/-- A hypothetical solution must contain at least log-log many
scaled omissions, hence that many double gaps. -/
theorem xing_loglog_gap_two_count :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      ((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)*(M:ℝ)/64≤
        ((ys.length-gapOneCount (a::ys):ℕ):ℝ)*Real.log M := by
  obtain ⟨B,hB⟩:=xing_integral_loglog_card
  refine ⟨max B 8,?_⟩
  intro M hM a ys hx hm
  let xs:=a::ys
  have hg:=hx.2.2.1
  have hpos:∀ n∈xs,0<n:=fun n hn=>by have:=hx.2.1 n hn;omega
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
  have hh:=hB M ((le_max_left _ _).trans hM) a xs.toFinset ha hageo hA hsum
  have hcount:=xing_gap_two_count_identity a ys hg
  rw [hm] at hcount
  have hc:xs.toFinset.card=ys.length+1:=by
    rw [List.toFinset_card_of_nodup (smallGaps_nodup _ hg)]
    simp [xs]
  have hcard:=Finset.card_le_card hA
  rw [hc,Nat.card_Icc] at hcard
  have he:M-a+1=xs.toFinset.card+(ys.length-gapOneCount (a::ys)):=by
    rw [hc]
    omega
  rw [he,Nat.cast_add] at hh
  linarith
#print axioms xing_gap_two_count_identity
#print axioms xing_loglog_gap_two_count
end Erdos287
