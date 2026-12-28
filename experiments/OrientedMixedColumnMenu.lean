import MixedColumnActualPairMenu

open scoped BigOperators
namespace Erdos287
/-- The active site may be above or below its partner. Sorting
the two physical sites negates some weights, which only
translates their complete subset-residue menu. -/
theorem signed_pair_menu_orientation (p:ℕ) (J:Finset ℕ) (w:ℕ→ZMod p)
    (neg:ℕ→Prop) [DecidablePred neg]
    (hfull:∀ t:ZMod p,∃ S⊆J,∑ q∈S,w q=t):
    ∀ t:ZMod p,∃ S⊆J,∑ q∈S,(if neg q then -w q else w q)=t := by
  classical
  let A:=J.filter neg
  intro t
  obtain ⟨S,hS,hs⟩:=hfull (t+∑ j∈A,w j)
  let T:=(S\A)∪(A\S)
  have hT:T⊆J:=Finset.union_subset (Finset.sdiff_subset.trans hS) (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hTA:T\A=S\A:=by ext j;simp [T];tauto
  have hTA':T∩A=A\S:=by ext j;simp [T];tauto
  have ht:(∑ j∈T\A,w j)-(∑ j∈T∩A,w j)=t:=by
    rw [hTA,hTA']
    have h1:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=S) (s₂:=A))
    have h2:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=A) (s₂:=S))
    have h3:S\(S∩A)=S\A:=by ext j;simp
    have h4:A\(A∩S)=A\S:=by ext j;simp
    rw [h3,hs] at h1
    rw [h4,Finset.inter_comm A S] at h2
    calc
      _=(∑ j∈S\A,w j)+(∑ j∈S∩A,w j)-((∑ j∈A\S,w j)+(∑ j∈S∩A,w j)):=by abel
      _=t:=by rw [h1,h2];abel
  refine ⟨T,hT,?_⟩
  have he:∀ q∈T,(if neg q then -w q else w q)=(if q∈A then -w q else w q):=by
    intro q hq
    simp [A,hT hq]
  rw [Finset.sum_congr rfl he]
  let v:=fun q=>if q∈A then -w q else w q
  have hsum:=Finset.sum_sdiff (f:=v) (Finset.inter_subset_left (s₁:=T) (s₂:=A))
  have hsub:T\(T∩A)=T\A:=by ext q;simp
  rw [hsub] at hsum
  have h1:∑ q∈T\A,v q=∑ q∈T\A,w q:=Finset.sum_congr rfl (fun q hq=>by simp [v,(Finset.mem_sdiff.mp hq).2])
  have h2:∑ q∈T∩A,v q=-(∑ q∈T∩A,w q):=by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun q hq=>by simp [v,(Finset.mem_inter.mp hq).2])
  rw [h1,h2,←sub_eq_add_neg,ht] at hsum
  exact hsum.symm
#print axioms signed_pair_menu_orientation
end Erdos287
