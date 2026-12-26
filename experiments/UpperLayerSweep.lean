import UpperLayerCorrection
open scoped BigOperators
namespace Erdos287

/-- A sequence of local correction certificates can be executed
without dependence on the unknown starting digit. The invariant
requires every new correction to preserve each earlier test. -/
theorem sequential_clear_tests {I:Type*} [DecidableEq I]
    (L:List I) (D:I→ℤ) (N:ℤ) (P:Finset I)
    (hP:∀ i∈P,D i∣N)
    (hstep:∀ i∈L,∀ P':Finset I,∀ z:ℤ,(∀ j∈P',D j∣z)→
      ∃ c:ℤ,D i∣z-c ∧ (∀ j∈P',D j∣c)) :
    ∃ z:ℤ,∀ i∈P∪L.toFinset,D i∣z := by
  classical
  induction L generalizing N P with
  | nil=>exact ⟨N,by simpa using hP⟩
  | cons i L ih=>
    obtain ⟨c,hc,hpres⟩:=hstep i (by simp) P N hP
    have hP':∀ j∈insert i P,D j∣N-c := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hc
      · exact dvd_sub (hP j hj) (hpres j hj)
    obtain ⟨z,hz⟩:=ih (N-c) (insert i P) hP' (fun j hj=>hstep j (by simp [hj]))
    exact ⟨z,by simpa [Finset.insert_union,Finset.union_insert] using hz⟩

/-- Carry-preserving corrections with a resource budget compose.
This is a finite bookkeeping theorem, not an assertion of the
existence of all reserves. -/
theorem sequential_clear_cost {I:Type*} [DecidableEq I]
    (L:List I) (D:I→ℤ) (N:ℤ) (P:Finset I)
    (R:I→Finset ℕ) (w:ℕ→ℤ) (H:I→ℕ)
    (hP:∀ i∈P,D i∣N)
    (hstep:∀ i∈L,∀ P':Finset I,∀ z:ℤ,(∀ j∈P',D j∣z)→
      ∃ S⊆R i,S.card≤H i ∧ D i∣z-∑ n∈S,w n ∧ (∀ j∈P',D j∣∑ n∈S,w n))
    (hd:L.Pairwise (fun i j=>Disjoint (R i) (R j))) :
    ∃ S⊆L.toFinset.biUnion R,S.card≤(L.map H).sum ∧
      ∀ i∈P∪L.toFinset,D i∣N-∑ n∈S,w n := by
  classical
  induction L generalizing N P with
  | nil=>exact ⟨∅,by simp,by simp,by simpa using hP⟩
  | cons i L ih=>
    obtain ⟨S,hS,hSc,hclear,hpres⟩ := hstep i (by simp) P N hP
    have hP':∀ j∈insert i P,D j∣N-∑ n∈S,w n := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hclear
      · exact dvd_sub (hP j hj) (hpres j hj)
    have hp:=List.pairwise_cons.mp hd
    obtain ⟨T,hT,hTc,hfinal⟩ := ih (N-∑ n∈S,w n) (insert i P) hP' (fun j hj=>hstep j (by simp [hj])) hp.2
    have hdis:Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,hj,hxj⟩:=Finset.mem_biUnion.mp (hT hy)
      exact Finset.disjoint_left.mp (hp.1 j (List.mem_toFinset.mp hj)) (hS hx) hxj
    refine ⟨S∪T,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact Finset.mem_biUnion.mpr ⟨i,by simp,hS hx⟩
      · obtain ⟨j,hj,hxj⟩:=Finset.mem_biUnion.mp (hT hx)
        exact Finset.mem_biUnion.mpr ⟨j,by simp [List.mem_toFinset.mp hj],hxj⟩
    · rw [Finset.card_union_of_disjoint hdis]
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro j hj
      have hj':j∈insert i P∪L.toFinset := by simpa [Finset.union_insert,Finset.insert_union] using hj
      have hh:=hfinal j hj'
      rw [Finset.sum_union hdis]
      convert hh using 1 <;> ring
#print axioms sequential_clear_tests
#print axioms sequential_clear_cost
end Erdos287
