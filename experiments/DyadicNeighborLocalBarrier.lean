import DyadicNearNeighborHeight
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- At every sufficiently large sixth-power binary scale, each
neighbor of the top dyadic carrier can be retained in an individual
prime row passing the mod-p test. These per-prime masks need not
agree with each other, nor have reciprocal sum one. -/
theorem eventually_dyadic_neighbors_locally_allowed :
    ∀ᶠ m:ℕ in atTop,∀ M a p n:ℕ,
      2^(6*m)+2≤M→M<2^(6*m+1)→0<a→2*a≤M→
      p.Prime→p≤M→(n=2^(6*m)-1 ∨ n=2^(6*m)+1)→a≤n→
      ∃ A⊆Finset.Icc a M,n∈A ∧ (∑ j∈A,((Nat.lcmUpto M/j:ℕ):ZMod p))=0 := by
  filter_upwards [eventually_prescribed_maximal_row 7 (by decide),eventually_ge_atTop (4:ℕ)] with m hm hm4
  intro M a p n hM htop ha half hp hpM hn han
  have hnM:n≤M:=by omega
  have hn0:0<n:=by omega
  let e:=Nat.log p M
  let Q:=p^e
  by_cases hv:n.factorization p<e
  · refine ⟨{n},Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨han,hnM⟩),by simp,?_⟩
    simpa using nonmaximal_row_weight_zero M p n hp ⟨hn0,hnM⟩ hv
  · have hQ:0<Q:=pow_pos hp.pos _
    have hd:Q∣n:=(hp.pow_dvd_iff_le_factorization hn0.ne').mpr (by omega)
    let c:=n/Q
    have hc:Q*c=n:=by simpa [Q,c,Nat.mul_comm] using Nat.div_mul_cancel hd
    have hh:2^m≤M/Q:=by
      apply dyadic_neighbor_height_scale m M p hm4 (by omega) hp
      rcases hn with h|h
      · exact Or.inl (h ▸ hd)
      · exact Or.inr (h ▸ hd)
    have hcp:c∈maximalRowPool a M p:=by
      apply Finset.mem_Icc.mpr
      change (a+Q-1)/Q≤c ∧ c≤M/Q
      constructor
      · apply (Nat.div_le_iff_le_mul_add_pred hQ).mpr
        omega
      · apply (Nat.le_div_iff_mul_le hQ).mpr
        simpa [Nat.mul_comm] using (show Q*c≤M by omega)
    have hcard:4*({c}:Finset ℕ).card≤M/Q:=by
      have h4:4≤(2^m:ℕ):=by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 2≤m by omega)
      simpa using h4.trans hh
    obtain ⟨A,hA,hinclude,hzero⟩:=hm M (6*m) htop (by omega) a p ha half hp hpM hh
      {c} (Finset.singleton_subset_iff.mpr hcp) hcard
    refine ⟨A,hA,?_,hzero⟩
    apply hinclude
    exact Finset.mem_image.mpr ⟨c,by simp,hc⟩
#print axioms eventually_dyadic_neighbors_locally_allowed
end Erdos287
