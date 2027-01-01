import XingPinnedModDP
open scoped BigOperators
namespace Erdos287
/-- The 5-row {5,10,15} has an attainable numerator interval [6,11]
which contains 10, but its optional residues are only 0,2,3.
Pinning 5 requires residue 4 and is impossible. -/
theorem xing_pinned_mod_fixture (A:Finset ℕ)
    (hA:A⊆Finset.Icc 5 15) (h5:5∈A)
    (hpass:Nat.lcmUpto 15/xingOddLCM 3∣∑ n∈A,Nat.lcmUpto 15/n):False := by
  have hP:({5}:Finset ℕ)⊆A:=Finset.singleton_subset_iff.mpr h5
  have h:=xing_pinned_mod_dp A (Finset.Icc 5 15) {5} 5 3 15 5 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n hn=>Finset.mem_Icc.mp (hA hn)) hA hP hpass
  have he:((Finset.Icc 1 3).filter (fun j=>5*j∈({5}:Finset ℕ)))={1}:=by decide
  have hv:((Finset.Icc 1 3).filter (fun j=>5*j∈Finset.Icc 5 15))={1,2,3}:=by decide
  dsimp at h
  rw [he,hv] at h
  have hlist:(({1,2,3} \ {1}:Finset ℕ).sort (·≤·))=[2,3]:=by
    have heq:({1,2,3} \ {1}:Finset ℕ)=([2,3]:List ℕ).toFinset:=by decide
    rw [heq]
    apply List.SortedLT.sort_toFinset
    decide
  rw [hlist] at h
  have hbad:¬(5-(∑ j∈({1}:Finset ℕ),Nat.lcmUpto 3/j)%5)%5∈
    xingTopModDP 5 (fun j=>Nat.lcmUpto 3/j) [2,3]:=by decide +kernel
  exact hbad h

theorem xing_pinned_mod_interval_pass :
    (6+5-1)/5≤11/5 := by decide

#print axioms xing_pinned_mod_fixture
#print axioms xing_pinned_mod_interval_pass
end Erdos287
