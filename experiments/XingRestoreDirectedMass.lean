import XingRestoreDirectedContacts
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A zero-mass correction region can be undone without affecting the
rest of the mass, and without affecting geometry if no dangerous directed boundary
contact occurs. -/
theorem xing_restore_directed_mass (A B R:Finset ℕ) (a M:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hmass:(∑ n∈A∩R,(1:ℚ)/n)=∑ n∈B∩R,(1:ℚ)/n)
    (hcontact:∀ i : ℕ, a ≤ i → i < M →
      (i∈R∧i+1∉R→¬(i∉A∧i∈B∧i+1∈A∧i+1∉B))∧
      (i∉R∧i+1∈R→¬(i∈A∧i∉B∧i+1∉A∧i+1∈B))):
    gapSafe ((B\R)∪(A∩R)) a M ∧
      (∑ n∈(B\R)∪(A∩R),(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n := by
  refine ⟨(xing_restore_directed_contacts A B R a M hA hB).mpr hcontact,?_⟩
  have hsplit:(B\R)∪(B∩R)=B:=by ext n;simp
  have hdA:Disjoint (B\R) (A∩R):=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hm).2)
  have hdB:Disjoint (B\R) (B∩R):=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hm).2)
  rw [Finset.sum_union hdA,hmass,←Finset.sum_union hdB,hsplit]
#print axioms xing_restore_directed_mass
end
end Erdos287
