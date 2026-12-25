import PrimitiveZeroDecomposition
import PrimitiveRowLength
open scoped BigOperators
section
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G] [Fintype G]
def nonemptySubsums (w : I→G) (B : Finset I) : Finset G :=
  ((B.powerset.filter Finset.Nonempty).image fun S=>∑ i∈S,w i)
/-- Transfer an external lower bound on zero-sum-free sets to primitive blocks.
The external lower bound is an explicit hypothesis, not an asserted axiom. -/
theorem primitive_subsum_bound (w : I→G) (B : Finset I) (b : I)
    (hB : primitiveZero w B) (hb : b∈B)
    (L : ℕ → ℕ)
    (hLower : ∀ C⊆B, (∀ S⊆C,S.Nonempty → (∑ i∈S,w i)≠0) →
      L C.card ≤ (nonemptySubsums w C).card) :
    L (B.card-1) < Fintype.card G := by
  let C := B.erase b
  have hC : C⊆B := Finset.erase_subset _ _
  have hn : ∀ S⊆C,S.Nonempty → (∑ i∈S,w i)≠0 := by
    intro S hs hsn
    have hsub : S⊆B := hs.trans hC
    have hne : S≠B := by
      intro he
      subst S
      exact Finset.notMem_erase b B (hs hb)
    exact hB.2.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩) hsn
  have h0 : 0∉nonemptySubsums w C := by
    intro hh
    obtain ⟨S,hs,he⟩ := Finset.mem_image.mp hh
    obtain ⟨hs',hne⟩ := Finset.mem_filter.mp hs
    exact hn S (Finset.mem_powerset.mp hs') hne he
  have hlt : (nonemptySubsums w C).card < Fintype.card G := by
    have hh : nonemptySubsums w C ⊂ (Finset.univ : Finset G) := by
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun he=>h0 (he.symm ▸ Finset.mem_univ 0)⟩
    simpa using Finset.card_lt_card hh
  have h := (hLower C hC hn).trans_lt hlt
  simpa [C,Finset.card_erase_of_mem hb] using h
#print axioms primitive_subsum_bound

/-- Specialization to the triangular bound at odd prime powers, conditional on
the precise zero-sum-free lower-bound hypothesis. -/
theorem primitive_triangular_transfer (w : I→G) (B : Finset I) (b : I)
    (hB : primitiveZero w B) (hb : b∈B)
    (hLower : ∀ C⊆B, (∀ S⊆C,S.Nonempty → (∑ i∈S,w i)≠0) →
      (C.card*(C.card+1))/2≤(nonemptySubsums w C).card) :
    (B.card*(B.card-1))/2<Fintype.card G := by
  have hpos : 0<B.card := Finset.card_pos.mpr ⟨b,hb⟩
  have hh := primitive_subsum_bound w B b hB hb (fun k=>k*(k+1)/2) hLower
  have he : B.card-1+1=B.card := by omega
  rw [he,Nat.mul_comm] at hh
  exact hh
#print axioms primitive_triangular_transfer
end
