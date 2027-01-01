import CrootProtectedRowPeeling
namespace Erdos287
open scoped BigOperators
noncomputable section
/-- Each row can be locally protected; a cross-row adjacency exclusion
is then enough to protect the entire union, even with overlaps. -/
theorem croot_independent_row_union_guards (A I:Finset ℕ) (R:ℕ→Finset ℕ) (a M:ℕ)
    (hlocal:∀ i∈I,∀ n∈R i,a<n∧n<M∧n-1∈A\R i∧n+1∈A\R i)
    (hcross:∀ i∈I,∀ j∈I,i≠j→∀ n∈R i,n-1∉R j∧n+1∉R j):
    ∀ n∈I.biUnion R,a<n∧n<M∧n-1∈A\I.biUnion R∧n+1∈A\I.biUnion R:=by
  intro n hn
  obtain ⟨i,hi,hni⟩:=Finset.mem_biUnion.mp hn
  obtain ⟨ha,hm,hp,hq⟩:=hlocal i hi n hni
  refine ⟨ha,hm,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,?_⟩,
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1,?_⟩⟩
  · intro h
    obtain ⟨j,hj,hnj⟩:=Finset.mem_biUnion.mp h
    by_cases hij:i=j
    · subst j
      exact (Finset.mem_sdiff.mp hp).2 hnj
    · exact (hcross i hi j hj hij n hni).1 hnj
  · intro h
    obtain ⟨j,hj,hnj⟩:=Finset.mem_biUnion.mp h
    by_cases hij:i=j
    · subst j
      exact (Finset.mem_sdiff.mp hq).2 hnj
    · exact (hcross i hi j hj hij n hni).2 hnj
/-- In particular a common parity for all removable sites guarantees
cross-row nonadjacency, provided the local guards are satisfied. -/
theorem croot_parity_row_union_guards (A I:Finset ℕ) (R:ℕ→Finset ℕ) (a M r:ℕ)
    (hlocal:∀ i∈I,∀ n∈R i,a<n∧n<M∧n-1∈A\R i∧n+1∈A\R i)
    (hpar:∀ i∈I,∀ n∈R i,n%2=r):
    ∀ n∈I.biUnion R,a<n∧n<M∧n-1∈A\I.biUnion R∧n+1∈A\I.biUnion R:=by
  apply croot_independent_row_union_guards A I R a M hlocal
  intro i hi j hj _ n hn
  have hnpos:0<n:=(Nat.zero_le a).trans_lt (hlocal i hi n hn).1
  have h:=hpar i hi n hn
  constructor <;> intro hh
  · have hh':=(hpar j hj _ hh)
    omega
  · have hh':=(hpar j hj _ hh)
    omega
#print axioms croot_independent_row_union_guards
#print axioms croot_parity_row_union_guards
end
end Erdos287
