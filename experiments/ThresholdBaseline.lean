import ThresholdLCMDivisor
import CompactProtectedGeometry
open scoped BigOperators
namespace Erdos287
/-- Restoration of all inactive sites preserves the high test
and forces any initial omissions into the short prime-power rows.
This gives the precise baseline required for protected repairs. -/
theorem threshold_baseline_of_high_test (M B a K:ℕ) (hB:B≤M) (ha:0<a) (hK:M≤K*B)
    (A:Finset ℕ) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d):
    ∃ S⊆Finset.Icc a M,A⊆S∧compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      ∀ x∈Finset.Icc a M,x∉S→∃ m j r:ℕ,1≤m∧m≤K∧0<j∧r.Prime∧r^j≤M∧x=m*r^j := by
  classical
  let D:=Nat.lcmUpto M/Nat.lcmUpto B
  let I:=Finset.Icc a M
  let U:=I.filter (fun d=>D∣Nat.lcmUpto M/d)
  let S:=A∪U
  have hU:U⊆I:=Finset.filter_subset _ _
  have hSI:S⊆I:=Finset.union_subset hA hU
  have hAS:A⊆S:=Finset.subset_union_left
  have hu:∀ d∈U,D∣Nat.lcmUpto M/d:=fun d hd=>(Finset.mem_filter.mp hd).2
  have hs:∑ d∈S,Nat.lcmUpto M/d=(∑ d∈A,Nat.lcmUpto M/d)+∑ d∈U\A,Nat.lcmUpto M/d:=by
    have he:S=A∪(U\A):=by ext d;simp [S]
    rw [he,Finset.sum_union]
    exact Finset.disjoint_left.mpr (fun d hd he=>(Finset.mem_sdiff.mp he).2 hd)
  refine ⟨S,hSI,hAS,⟨hAS hg.1,hAS hg.2.1,fun i hi hj=>(hg.2.2 i hi hj).imp (hAS ·) (hAS ·)⟩,?_,?_⟩
  · change D∣∑ d∈S,Nat.lcmUpto M/d
    rw [hs]
    exact dvd_add hpass (Finset.dvd_sum fun d hd=>hu d (Finset.mem_sdiff.mp hd).1)
  · intro x hx hxs
    have hxi:=Finset.mem_Icc.mp hx
    have hx0:=ha.trans_le hxi.1
    have hactive:¬D∣Nat.lcmUpto M/x:=by
      intro hh
      exact hxs (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hh⟩))
    exact threshold_active_short M B x K hB ⟨hx0,hxi.2⟩ hK hactive

#print axioms threshold_baseline_of_high_test
end Erdos287
