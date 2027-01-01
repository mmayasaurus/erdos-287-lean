import CrootDeletionContact
open scoped BigOperators
namespace Erdos287
noncomputable section
/-- Croot's small-row trimming can respect geometry when all deleted
sites lie in a protected independent set with both endpoints retained.
The mass cost of a row is charged once even if it overlaps earlier rows. -/
theorem croot_protected_union_deletion (A D:Finset ℕ) (a M:ℕ)
    (hg:gapSafe A a M) (hD:D⊆A)
    (ha:a∉D) (hM:M∉D)
    (hprotect:∀ n∈D,a<n∧n<M∧n-1∈A\D∧n+1∈A\D) :
    gapSafe (A\D) a M:=by
  refine ⟨Finset.mem_sdiff.mpr ⟨hg.1,ha⟩,Finset.mem_sdiff.mpr ⟨hg.2.1,hM⟩,?_⟩
  intro n hn hm
  rcases hg.2.2 n hn hm with hh|hh
  · by_cases hd:n∈D
    · exact Or.inr (hprotect n hd).2.2.2
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hh,hd⟩)
  · by_cases hd:n+1∈D
    · left
      have hp: n+1-1∈A\D:=(hprotect _ hd).2.2.1
      simpa using hp
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hh,hd⟩)
theorem croot_protected_union_mass (A D:Finset ℕ)
    (hD:D⊆A):
    (∑ n∈A\D,(1:ℚ)/n)=(∑ n∈A,(1:ℚ)/n)-(∑ n∈D,(1:ℚ)/n):=by
  have h:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hD
  linarith
#print axioms croot_protected_union_deletion
#print axioms croot_protected_union_mass
end
end Erdos287
