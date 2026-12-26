import ActualFullDyadicRepair
open scoped BigOperators
namespace Erdos287

/-- A binary-cleared even backbone can be completed with odd
neighbors of omitted even sites, using at most two new odd sites
per omission plus two odd endpoints. Every adjacent pair in the
interval has a selected site; only even endpoint retention can fail. -/
def dyadicNeighborCompletion (a M:ℕ) (R E:Finset ℕ) : Finset ℕ :=
  (E\R) ∪ ((Finset.Icc a M).filter (fun n=>n%2=1 ∧ (n=a ∨ n=M ∨ n-1∈R ∨ n+1∈R)))

theorem dyadic_completion_actual (a M:ℕ) (ha:0<a) (hwide:2*a<M)
    (he:2≤Nat.log 2 M) :
    ∃ R⊆(Finset.Icc a M).filter (fun n=>n%2=0),
      R.card≤Nat.log 2 M ∧
      let S:=dyadicNeighborCompletion a M R ((Finset.Icc a M).filter (fun n=>n%2=0))
      S⊆Finset.Icc a M ∧
      (∀ i : ℕ, a ≤ i → i < M → i∈S ∨ i+1∈S) ∧
      (a∉R →a∈S) ∧ (M∉R →M∈S) ∧
      2^Nat.log 2 M∣∑ n∈S,Nat.lcmUpto M/n := by
  classical
  let E:=(Finset.Icc a M).filter (fun n=>n%2=0)
  obtain ⟨R,hR,hcard,hdiv⟩:=full_even_backbone_dyadic_repair a M ha hwide he
  let J:=(Finset.Icc a M).filter (fun n=>n%2=1 ∧ (n=a ∨ n=M ∨ n-1∈R ∨ n+1∈R))
  change R⊆E at hR
  have hES:E\R⊆Finset.Icc a M:=Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hJS:J⊆Finset.Icc a M:=Finset.filter_subset _ _
  have hdis:Disjoint (E\R) J:=by
    apply Finset.disjoint_left.mpr
    intro n hn hj
    have h1: n%2=0:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2
    have h2:n%2=1:=(Finset.mem_filter.mp hj).2.1
    omega
  refine ⟨R,hR,hcard,?_⟩
  change E\R ∪ J⊆Finset.Icc a M ∧ _ ∧ _ ∧ _ ∧ 2^Nat.log 2 M∣∑ n∈E\R ∪ J,Nat.lcmUpto M/n
  refine ⟨Finset.union_subset hES hJS,?_,?_,?_,?_⟩
  · intro i hi hm
    have hI:i∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨hi,hm.le⟩
    have hJ:i+1∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    by_cases hp:i%2=0
    · by_cases hr:i∈R
      · right
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hJ,by omega,Or.inr (Or.inr (Or.inl (by simpa using hr)))⟩)
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hI,hp⟩,hr⟩))
    · by_cases hr:i+1∈R
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,by omega,Or.inr (Or.inr (Or.inr hr))⟩))
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hJ,by omega⟩,hr⟩))
  · intro h
    have hi:a∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    by_cases hn:a%2=0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi,hn⟩,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,by omega,Or.inl rfl⟩)
  · intro h
    have hi:M∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
    by_cases hn:M%2=0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi,hn⟩,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,by omega,Or.inr (Or.inl rfl)⟩)
  · exact odd_correction_preserves_dyadic M (E\R) J hdiv (fun n hn=>by
      have hI:=Finset.mem_Icc.mp (hJS hn)
      exact ⟨by omega,hI.2,(Finset.mem_filter.mp hn).2.1⟩) hdis
#print axioms dyadic_completion_actual
end Erdos287
