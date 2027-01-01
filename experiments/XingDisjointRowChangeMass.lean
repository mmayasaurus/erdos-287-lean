import XingDisjointRowBidirectional
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Every changed, pairwise disjoint equal-mass row costs at least
one denominator on each side. Total absolute changed mass is
therefore at least 2*I.card/M. -/
theorem xing_disjoint_row_change_mass (A B I:Finset ℕ) (R:ℕ→Finset ℕ) (M:ℕ)
    (hM:0<M) (hpos:∀ n∈A∪B,0<n∧n≤M)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hmass:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hchanged:∀ i∈I,∃ n∈R i,¬(n∈A↔n∈B)):
    (2*(I.card:ℚ))/(M:ℚ)≤∑ n∈(A\B)∪(B\A),(1:ℚ)/n := by
  have h := xing_disjoint_row_bidirectional A B I R (fun n hn=>(hpos n hn).1) hdis hmass hchanged
  have hAB:Disjoint (A\B) (B\A):=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hm).1)
  let S:=(A\B)∪(B\A)
  have hc:2*I.card≤S.card:=by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hAB]
    omega
  have hp:(0:ℚ)<M:=by positivity
  have hq:(2:ℚ)*(I.card:ℚ)≤S.card:=by exact_mod_cast hc
  calc
    _≤(S.card:ℚ)/M:=(div_le_div_iff_of_pos_right hp).mpr hq
    _=∑ n∈S,(1:ℚ)/M:=by simp [div_eq_mul_inv]
    _≤_:=Finset.sum_le_sum (fun n hn=>by
      have hh:n∈A∪B:=by
        rcases Finset.mem_union.mp hn with hn|hn
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hn).1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hn).1
      have h0:(0:ℚ)<n:=by exact_mod_cast (hpos n hh).1
      have hm:(n:ℚ)≤M:=by exact_mod_cast (hpos n hh).2
      exact one_div_le_one_div_of_le h0 hm)
#print axioms xing_disjoint_row_change_mass
end
end Erdos287
