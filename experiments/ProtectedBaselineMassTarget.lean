import BaselineProtectedPool
open scoped BigOperators
namespace Erdos287

/-- A safe baseline omission set may be enumerated by single-site
insertions, and each prefix repaired independently. This yields
an explicit near-target reciprocal mass, with every watched prime
cleared at full precision. -/
theorem protected_baseline_mass_target (P I F0 R U:Finset ℕ) (h:ℕ→ℕ) (a M:ℕ)
    (Pool:ℕ→ℕ→ℕ→Finset ℕ) (z:ℚ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M)
    (hFR:Disjoint F0 R) (hFI:F0⊆I) (hsep:separatedHoles F0) (haF:a∉F0) (hMF:M∉F0)
    (hpass:∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F0,Nat.lcmUpto M/n)
    (hU:U⊆I\F0) (haU:a∉U) (hMU:M∉U) (hsepU:separatedHoles U)
    (hU0:∀ n∈U,n-1∉F0 ∧ n+1∉F0 ∧ n∉R ∧ n-1∉R ∧ n+1∉R)
    (hUw:∀ p∈P,∀ n∈U,p^(Nat.log p M-(h p-1))∣Nat.lcmUpto M/n)
    (hpool:∀ p∈P,∀ (j:ℕ), (0 < j) → (j < h p) →∀ (r:ℕ), (0 < r) → (r < p) →
        2*(∑ p∈P,(h p-1))<(Pool p j r).card ∧
        ∀ n∈Pool p j r,a<n ∧ n<M ∧ n∈R ∧ n-1∉F0 ∧ n+1∉F0 ∧
          (∀ q∈P,q≠p→¬q∣n) ∧ ∃ c:ℕ,n=p^j*c ∧ c%p=r)
    (hhi:z+((∑ p∈P,(h p-1):ℕ):ℚ)/a≤∑ d∈I\F0,(1:ℚ)/d)
    (hlo:(∑ d∈I\(F0∪U),(1:ℚ)/d)≤z) :
    ∃ S⊆I,gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      |(∑ d∈S,(1:ℚ)/d)-z|≤(((∑ p∈P,(h p-1):ℕ)+1:ℕ):ℚ)/a := by
  classical
  let J:=∑ p∈P,(h p-1)
  let L:=U.toList
  let E:=fun i:ℕ=>(L.take i).toFinset
  let V:=fun i:ℕ=>I\(F0∪E i)
  have hE:∀ i,E i⊆U:=by
    intro i d hd
    exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hd))
  have h0:E 0=∅:=by simp [E]
  have hend:E L.length=U:=by
    dsimp [E]
    rw [List.take_length]
    simp [L]
  have hstep:∀ i<L.length,∃ d∈V i,V (i+1)=(V i).erase d:=by
    intro i hi
    let d:=L[i]
    have hd: d∈U:=Finset.mem_toList.mp (List.getElem_mem hi)
    have hdn:d∉E i:=by
      intro h
      have hh:=List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
      obtain ⟨j,hj,he⟩:=hh
      have hj':j < i := by simpa [List.length_take,hi.le] using hj
      have hjL:j < L.length :=hj'.trans hi
      have hl:(L.take i)[j]=L[j]:=List.getElem_take
      have hneq:i ≠ j := by omega
      have hnd:=Finset.nodup_toList U
      have hEq:L[j]=L[i]:=by rw [←hl,he]
      exact hneq ((List.Nodup.getElem_inj_iff hnd).mp hEq).symm
    have hdV:d∈V i:=Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hU hd)).1,by simp [(Finset.mem_sdiff.mp (hU hd)).2,hdn]⟩
    refine ⟨d,hdV,?_⟩
    have he:E (i+1)=insert d (E i):=by
      dsimp [E,d]
      rw [List.take_succ_eq_append_getElem hi,List.toFinset_append]
      simp [Finset.union_comm]
    rw [show V (i+1)=I\(F0∪E (i+1)) from rfl,he]
    ext x
    simp [V]
    tauto
  have hcomplete:∀ i≤L.length,∃ S⊆V i,(gapSafe S a M ∧ ∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧ (V i\S).card≤J:=by
    intro i hi
    obtain ⟨S,hS,hgap,hint,hcard⟩:=baseline_protected_completion P I F0 R U (E i) h a M Pool hI ha hwide hP hFR hFI hsep haF hMF hpass hU haU hMU hsepU hU0 hUw (hE i) hpool
    exact ⟨S,hS,⟨hgap,hint⟩,hcard⟩
  obtain ⟨S,hS,hOK,herror⟩:=completed_mass_crossing I V L.length a J ha (fun d hd=>by rw [hI] at hd;exact (Finset.mem_Icc.mp hd).1)
    (fun i hi=>Finset.sdiff_subset) hstep (fun S=>gapSafe S a M ∧ ∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) hcomplete z
    (by simpa [V,h0,J] using hhi) (by simpa [V,hend] using hlo)
  exact ⟨S,hS,hOK.1,hOK.2,herror⟩
#print axioms protected_baseline_mass_target
end Erdos287
